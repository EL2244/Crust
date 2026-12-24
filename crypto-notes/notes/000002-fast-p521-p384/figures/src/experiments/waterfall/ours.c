/* The scalar multiplications of the C implementation without what surrounds them in a call: programs for its interpreter that
 * load a scalar, multiply and stop.  They leave X and Z (or F², for the comb) as numbers, and clear nothing. */
#include "curve.c"
#include "ours.h"

int open_curve(struct ours *o, int bits, unsigned cpu)
{
    if (fastp_init(&o->curve, &o->work, bits, cpu)) return 1;
    const curve *c = (const curve *)&o->curve;
    for (enum code code = BASE; code <= TIMES; code++) {
        program p = {c, o->program[code - BASE], 0, 0, 0};
        frame f = begin(&p);
        scalar(&p, T0, 0);
        if (routine(c, code)) {
            word_op(&p, code, byte_of(code), WORK, T0, POINT);
        } else if (code == BASE) { /* the comb gives [2k]G */
            fastp_sum(&p, &c->shapes[SECRET], T0, T0, result, 1, 0);
            fastp_get(f, WORK, elem(result, 0));
            fastp_get(f, WORK + 2, elem(result, 2));
        }
        fastp_emit(&p, END, 0, 0, 0, 0);
    }
    const shape *s = &c->shapes[SECRET];
    o->comb = !routine(c, BASE), o->columns = s->columns, o->tables = s->count, o->bytes = 8 * (s->at[s->count] - s->at[0]);
    memory *m = memory_of(c, &o->own);
    o->memory = m->w, o->x = SLOT_AT(m, WORK), o->z = SLOT_AT(m, WORK + 2);
    return 0;
}

int core_base(struct ours *o, const uint8_t *k)
{
    const curve *c = (const curve *)&o->curve;
    return execute(c, o->program[0], (memory *)o->memory, o->comb ? c->store + c->base[SECRET] : text_of(c), k, 0, 0);
}

int core_mul(struct ours *o, const uint8_t *k, const uint64_t point[3][SLOT])
{
    memcpy(SLOT_AT((memory *)o->memory, POINT), point, 3 * 8 * SLOT);
    return execute((const curve *)&o->curve, o->program[1], (memory *)o->memory, 0, k, 0, 0);
}
