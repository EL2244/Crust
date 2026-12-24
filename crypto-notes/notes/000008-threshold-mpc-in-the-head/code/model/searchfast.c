/* The inner loops of search.py in C: values with gradients, elimination, copies and fingerprints.
   search.py runs without this module, with the same output. To build it in this folder:
   cc -O2 -shared -fPIC $(python3-config --includes) searchfast.c -o searchfast.so */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <structmember.h>

typedef unsigned long long u64;
typedef long long i64;

#define P ((1ULL << 61) - 1)

/* A hidden number with its gradient, a dictionary from symbol numbers to coefficients. */
typedef struct {
    PyObject_HEAD
    u64 number;
    PyObject *gradient;
    u64 gradient_hash; /* 0 until computed */
} Value;

/* Objects of search.py, set by setup(). */
static PyTypeObject *V;
static PyObject *EMPTY, *NEEDS, *OTHER_NEEDS, *MODEL_ERROR, *python_leaves;

#define IS_VALUE(o) (Py_TYPE(o) == V)
#define NONEMPTY(d) (PyDict_GET_SIZE(d) != 0)

/* ---- arithmetic modulo P */

static u64 mul(u64 a, u64 b)
{
    unsigned __int128 t = (unsigned __int128)a * b;
    u64 r = (u64)(t & P) + (u64)(t >> 61);
    r = (r & P) + (r >> 61);
    return r >= P ? r - P : r;
}

static u64 as_u64(PyObject *o) { return PyLong_AsUnsignedLongLong(o); }

/* *out = n mod P for any Python integer n. */
static int reduce_int(PyObject *n, u64 *out)
{
    int overflow;
    i64 x = PyLong_AsLongLongAndOverflow(n, &overflow);
    if (!overflow) {
        if (x == -1 && PyErr_Occurred())
            return -1;
        x %= (i64)P;
        *out = x < 0 ? x + P : x;
        return 0;
    }
    PyObject *p = PyLong_FromUnsignedLongLong(P);
    PyObject *r = p ? PyNumber_Remainder(n, p) : NULL;
    Py_XDECREF(p);
    if (!r)
        return -1;
    *out = as_u64(r);
    Py_DECREF(r);
    return 0;
}

static int set_coefficient(PyObject *g, PyObject *symbol, u64 c)
{
    PyObject *o = PyLong_FromUnsignedLongLong(c);
    if (!o)
        return -1;
    int r = PyDict_SetItem(g, symbol, o);
    Py_DECREF(o);
    return r;
}

/* g += b y */
static int accumulate(PyObject *g, u64 b, PyObject *y)
{
    Py_ssize_t pos = 0;
    PyObject *symbol, *c;
    while (PyDict_Next(y, &pos, &symbol, &c)) {
        u64 t = mul(as_u64(c), b);
        PyObject *old = PyDict_GetItemWithError(g, symbol);
        if (old)
            t = (t + as_u64(old)) % P;
        if (t ? set_coefficient(g, symbol, t) : old ? PyDict_DelItem(g, symbol) : 0)
            return -1;
    }
    return 0;
}

/* The gradient a x + b y, as a new reference; y may be NULL. */
static PyObject *combine(u64 a, PyObject *x, u64 b, PyObject *y)
{
    if (a == 1 && (!y || !NONEMPTY(y)))
        return Py_NewRef(x);
    PyObject *g = a == 1 ? PyDict_Copy(x) : PyDict_New();
    if (g && ((a != 1 && accumulate(g, a, x)) || (y && accumulate(g, b, y))))
        Py_CLEAR(g);
    return g;
}

/* ---- the type Value */

/* Takes over the reference to g. */
static PyObject *make(u64 number, PyObject *g)
{
    if (!g)
        return NULL;
    Value *r = (Value *)V->tp_alloc(V, 0);
    if (!r) {
        Py_DECREF(g);
        return NULL;
    }
    r->number = number;
    r->gradient = g;
    return (PyObject *)r;
}

/* Reads a value or an integer. Returns 0, or -1 on an error, or 1 for another type. */
static int operand(PyObject *o, u64 *number, PyObject **g)
{
    if (IS_VALUE(o)) {
        *number = ((Value *)o)->number;
        *g = ((Value *)o)->gradient;
        return 0;
    }
    if (!PyLong_Check(o))
        return 1;
    *g = EMPTY;
    return reduce_int(o, number);
}

enum operation { ADD, SUBTRACT, MULTIPLY };

static PyObject *binary(PyObject *x, PyObject *y, enum operation op)
{
    u64 a, b;
    PyObject *ga, *gb;
    int status = operand(x, &a, &ga);
    if (!status)
        status = operand(y, &b, &gb);
    if (status < 0)
        return NULL;
    if (status > 0)
        Py_RETURN_NOTIMPLEMENTED;
    if (op == ADD)
        return make((a + b) % P, NONEMPTY(ga) ? combine(1, ga, 1, gb) : Py_NewRef(gb));
    if (op == SUBTRACT)
        return make((a + P - b) % P, combine(1, ga, P - 1, gb));
    return make(mul(a, b), combine(b, ga, a, gb));
}

static PyObject *value_add(PyObject *x, PyObject *y) { return binary(x, y, ADD); }
static PyObject *value_subtract(PyObject *x, PyObject *y) { return binary(x, y, SUBTRACT); }
static PyObject *value_multiply(PyObject *x, PyObject *y) { return binary(x, y, MULTIPLY); }

static PyObject *value_negative(PyObject *x)
{
    Value *a = (Value *)x;
    return make((P - a->number) % P, combine(P - 1, a->gradient, 0, NULL));
}

static PyObject *value_compare(PyObject *x, PyObject *y, int op)
{
    if (op != Py_EQ && op != Py_NE)
        Py_RETURN_NOTIMPLEMENTED;
    u64 b;
    PyObject *g;
    int status = operand(y, &b, &g);
    if (status < 0)
        return NULL;
    int equal = status == 0 && b == ((Value *)x)->number;
    return PyBool_FromLong(equal == (op == Py_EQ));
}

static Py_hash_t value_hash(PyObject *x) { return (Py_hash_t)((Value *)x)->number; }

static PyObject *value_new(PyTypeObject *type, PyObject *args, PyObject *keywords)
{
    PyObject *v, *g = EMPTY;
    u64 number;
    if (!PyArg_ParseTuple(args, "O!|O!", &PyLong_Type, &v, &PyDict_Type, &g) || reduce_int(v, &number))
        return NULL;
    return make(number, Py_NewRef(g));
}

static void value_free(Value *a)
{
    Py_XDECREF(a->gradient);
    Py_TYPE(a)->tp_free((PyObject *)a);
}

static PyMemberDef value_members[] = {
    {"v", T_ULONGLONG, offsetof(Value, number), READONLY},
    {"g", T_OBJECT, offsetof(Value, gradient), READONLY},
    {NULL},
};
static PyNumberMethods value_number = {
    .nb_add = value_add,
    .nb_subtract = value_subtract,
    .nb_multiply = value_multiply,
    .nb_negative = value_negative,
};
static PyTypeObject ValueType = {
    PyVarObject_HEAD_INIT(NULL, 0)
    .tp_name = "searchfast.Value",
    .tp_basicsize = sizeof(Value),
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE,
    .tp_new = value_new,
    .tp_dealloc = (destructor)value_free,
    .tp_hash = value_hash,
    .tp_richcompare = value_compare,
    .tp_as_number = &value_number,
    .tp_members = value_members,
};

/* ---- elimination on a sparse row, sorted by symbol number */

typedef struct {
    i64 number;
    u64 coefficient;
    PyObject *symbol;
} Entry;

typedef struct {
    Entry *entries;
    int low, end, capacity; /* entries below low have been eliminated */
    Entry buffer[48];
} Row;

static void row_init(Row *r)
{
    r->entries = r->buffer;
    r->low = r->end = 0;
    r->capacity = 48;
}

static void row_free(Row *r)
{
    if (r->entries != r->buffer)
        PyMem_Free(r->entries);
}

static int row_add(Row *r, PyObject *symbol, u64 c)
{
    i64 number = PyLong_AsLongLong(symbol);
    int a = r->low, b = r->end;
    while (a < b) {
        int middle = (a + b) / 2;
        if (r->entries[middle].number < number)
            a = middle + 1;
        else
            b = middle;
    }
    if (a < r->end && r->entries[a].number == number) {
        r->entries[a].coefficient = (r->entries[a].coefficient + c) % P;
        return 0;
    }
    if (r->end == r->capacity) {
        Entry *larger = PyMem_Malloc(2 * r->capacity * sizeof(Entry));
        if (!larger) {
            PyErr_NoMemory();
            return -1;
        }
        memcpy(larger, r->entries, r->end * sizeof(Entry));
        row_free(r);
        r->entries = larger;
        r->capacity *= 2;
    }
    memmove(r->entries + a + 1, r->entries + a, (r->end - a) * sizeof(Entry));
    r->entries[a] = (Entry){number, c, symbol};
    r->end++;
    return 0;
}

/* Eliminates with the echelon rows. Returns 1 if nothing remains, 0 if a rest remains, -1 on an error. */
static int eliminate(Row *r, PyObject *rows)
{
    for (;;) {
        while (r->low < r->end && !r->entries[r->low].coefficient)
            r->low++;
        if (r->low == r->end)
            return 1;
        Entry least = r->entries[r->low];
        PyObject *pivot = PyDict_GetItemWithError(rows, least.symbol);
        if (!pivot)
            return PyErr_Occurred() ? -1 : 0;
        r->low++;
        Py_ssize_t pos = 0;
        PyObject *symbol, *c;
        while (PyDict_Next(pivot, &pos, &symbol, &c))
            if (PyLong_AsLongLong(symbol) != least.number &&
                row_add(r, symbol, mul(as_u64(c), P - least.coefficient)))
                return -1;
    }
}

/* reduce(rows, g): Knowledge.reduce */
static PyObject *py_reduce(PyObject *self, PyObject *const *args, Py_ssize_t n)
{
    Row r;
    row_init(&r);
    Py_ssize_t pos = 0;
    PyObject *symbol, *c, *out = NULL;
    while (PyDict_Next(args[1], &pos, &symbol, &c))
        if (row_add(&r, symbol, as_u64(c)))
            goto end;
    int status = eliminate(&r, args[0]);
    if (status == 1)
        out = Py_NewRef(EMPTY);
    else if (status == 0 && r.low == 0)
        out = Py_NewRef(args[1]);
    else if (status == 0 && (out = PyDict_New()))
        for (int i = r.low; i < r.end; i++)
            if (r.entries[i].coefficient && set_coefficient(out, r.entries[i].symbol, r.entries[i].coefficient)) {
                Py_CLEAR(out);
                break;
            }
end:
    row_free(&r);
    return out;
}

static int knows(PyObject *rows, PyObject *seen, PyObject *y);

static int knows_all(PyObject *rows, PyObject *seen, PyObject *needs)
{
    int status = 1;
    for (Py_ssize_t i = 0; status > 0 && i < PyTuple_GET_SIZE(needs); i++)
        status = knows(rows, seen, PyTuple_GET_ITEM(needs, i));
    return status;
}

static int knows(PyObject *rows, PyObject *seen, PyObject *y)
{
    if (!IS_VALUE(y)) {
        PyErr_SetString(MODEL_ERROR, "not a value");
        return -1;
    }
    if (Py_EnterRecursiveCall(" in knows"))
        return -1;
    Row r;
    row_init(&r);
    int status = -1;
    Py_ssize_t pos = 0;
    PyObject *symbol, *c;
    while (PyDict_Next(((Value *)y)->gradient, &pos, &symbol, &c)) {
        PyObject *needs = PyDict_GetItemWithError(NEEDS, symbol);
        if (needs && !PySet_Contains(seen, symbol)) {
            /* An oracle output that the view has not met: known if its inputs are. */
            PyObject *others = PyDict_GetItemWithError(OTHER_NEEDS, symbol);
            status = knows_all(rows, seen, needs);
            for (Py_ssize_t j = 0; status == 0 && others && j < PyList_GET_SIZE(others); j++)
                status = knows_all(rows, seen, PyList_GET_ITEM(others, j));
            if (status <= 0)
                goto end;
        } else if (row_add(&r, symbol, as_u64(c))) {
            status = -1;
            goto end;
        }
    }
    status = eliminate(&r, rows);
end:
    Py_LeaveRecursiveCall();
    row_free(&r);
    return status;
}

/* knows(rows, seen, y): Knowledge.knows */
static PyObject *py_knows(PyObject *self, PyObject *const *args, Py_ssize_t n)
{
    int status = knows(args[0], args[1], args[2]);
    return status < 0 ? NULL : PyBool_FromLong(status);
}

/* ---- nested terms */

static PyObject *clone_term(PyObject *x)
{
    PyTypeObject *type = Py_TYPE(x);
    if (type == &PySet_Type)
        return PySet_New(x);
    if (type == &PyDict_Type) {
        PyObject *r = PyDict_New(), *k, *v;
        Py_ssize_t pos = 0;
        while (r && PyDict_Next(x, &pos, &k, &v)) {
            PyObject *c = clone_term(v);
            if (!c || PyDict_SetItem(r, k, c))
                Py_CLEAR(r);
            Py_XDECREF(c);
        }
        return r;
    }
    if (type == &PyList_Type || type == &PyTuple_Type) {
        Py_ssize_t n = PySequence_Fast_GET_SIZE(x);
        PyObject *r = type == &PyList_Type ? PyList_New(n) : PyTuple_New(n);
        int changed = type == &PyList_Type;
        for (Py_ssize_t i = 0; r && i < n; i++) {
            PyObject *item = PySequence_Fast_ITEMS(x)[i], *c = clone_term(item);
            if (!c)
                Py_CLEAR(r);
            else
                PySequence_Fast_ITEMS(r)[i] = c;
            changed |= c != item;
        }
        if (r && !changed) { /* a tuple without mutable parts is shared */
            Py_DECREF(r);
            r = Py_NewRef(x);
        }
        return r;
    }
    return Py_NewRef(x);
}

static PyObject *py_clone(PyObject *self, PyObject *x) { return clone_term(x); }

static u64 mix(u64 x)
{
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

/* Ordered containers chain the hashes of their items, unordered ones add them. */
static int fingerprint(PyObject *x, u64 *out)
{
    PyTypeObject *type = Py_TYPE(x);
    Py_ssize_t pos = 0;
    PyObject *k, *v;
    u64 h = 0, a, b;
    if (type == V) {
        Value *value = (Value *)x;
        if (!value->gradient_hash) {
            while (PyDict_Next(value->gradient, &pos, &k, &v))
                h += mix(mix(as_u64(k)) ^ as_u64(v));
            value->gradient_hash = mix(h) | 1;
        }
        h = mix(mix(value->number) ^ value->gradient_hash);
    } else if (type == &PyLong_Type || type == &PyBool_Type) {
        h = mix(PyLong_AsUnsignedLongLongMask(x));
    } else if (type == &PyTuple_Type || type == &PyList_Type) {
        Py_ssize_t n = PySequence_Fast_GET_SIZE(x);
        h = mix(n + 0x7000000000000001ULL);
        for (Py_ssize_t i = 0; i < n; i++) {
            if (fingerprint(PySequence_Fast_ITEMS(x)[i], &a))
                return -1;
            h = mix(h ^ a) + i;
        }
    } else if (type == &PyDict_Type) {
        while (PyDict_Next(x, &pos, &k, &v)) {
            if (fingerprint(k, &a) || fingerprint(v, &b))
                return -1;
            h += mix(mix(a) ^ b);
        }
        h = mix(h ^ 0x6464646464646464ULL);
    } else if (type == &PySet_Type || type == &PyFrozenSet_Type) {
        PyObject *iterator = PyObject_GetIter(x);
        if (!iterator)
            return -1;
        while ((k = PyIter_Next(iterator))) {
            int error = fingerprint(k, &a);
            Py_DECREF(k);
            if (error)
                break;
            h += mix(a);
        }
        Py_DECREF(iterator);
        if (PyErr_Occurred())
            return -1;
        h = mix(h ^ 0x7373737373737373ULL);
    } else {
        Py_hash_t python_hash = PyObject_Hash(x);
        if (python_hash == -1)
            return -1;
        h = mix((u64)python_hash ^ 0x6f6f6f6f6f6f6f6fULL);
    }
    *out = h;
    return 0;
}

static PyObject *py_fingerprint(PyObject *self, PyObject *x)
{
    u64 h;
    return fingerprint(x, &h) ? NULL : PyLong_FromUnsignedLongLong(h >> 3);
}

static int leaves(PyObject *x, PyObject *out)
{
    PyTypeObject *type = Py_TYPE(x);
    if (type == V)
        return PyList_Append(out, x);
    if (type == &PyUnicode_Type || type == &PyLong_Type || type == &PyBool_Type || x == Py_None)
        return 0;
    if (type == &PyTuple_Type || type == &PyList_Type) {
        for (Py_ssize_t i = 0; i < PySequence_Fast_GET_SIZE(x); i++)
            if (leaves(PySequence_Fast_ITEMS(x)[i], out))
                return -1;
        return 0;
    }
    PyObject *r = PyObject_CallFunctionObjArgs(python_leaves, x, out, NULL);
    Py_XDECREF(r);
    return r ? 0 : -1;
}

/* leaves(x, out=None) */
static PyObject *py_leaves(PyObject *self, PyObject *const *args, Py_ssize_t n)
{
    PyObject *out = n > 1 && args[1] != Py_None ? Py_NewRef(args[1]) : PyList_New(0);
    if (out && leaves(args[0], out))
        Py_CLEAR(out);
    return out;
}

static PyObject *py_setup(PyObject *self, PyObject *args)
{
    if (!PyArg_ParseTuple(args, "OOOOOO", &V, &EMPTY, &NEEDS, &OTHER_NEEDS, &MODEL_ERROR, &python_leaves))
        return NULL;
    Py_INCREF(args); /* keeps the six objects alive */
    Py_RETURN_NONE;
}

static PyMethodDef methods[] = {
    {"setup", py_setup, METH_VARARGS},
    {"reduce", (PyCFunction)py_reduce, METH_FASTCALL},
    {"knows", (PyCFunction)py_knows, METH_FASTCALL},
    {"clone", py_clone, METH_O},
    {"fingerprint", py_fingerprint, METH_O},
    {"leaves", (PyCFunction)py_leaves, METH_FASTCALL},
    {NULL},
};
static struct PyModuleDef module = {PyModuleDef_HEAD_INIT, "searchfast", NULL, -1, methods};

PyMODINIT_FUNC PyInit_searchfast(void)
{
    if (PyType_Ready(&ValueType))
        return NULL;
    PyObject *m = PyModule_Create(&module);
    if (m)
        PyModule_AddObjectRef(m, "Value", (PyObject *)&ValueType);
    return m;
}
