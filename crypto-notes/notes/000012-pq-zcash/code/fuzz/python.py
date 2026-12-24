"""python.py MODULE.FUNCTION PLACE REFUSAL PROGRAM [WORD ...]: runs a program, and hands argument number PLACE of the
function to the loop in python.so. An exception other than REFUSAL ends the run. The text in
the variable FIRST runs before the loop, and that in THEN after each call, on its result and the caller's names."""

import builtins, ctypes, os, runpy, sys, traceback, zlib

(module, name), place, refusal = sys.argv[1].split('.', 1), int(sys.argv[2]), sys.argv[3]
library = ctypes.CDLL(os.path.dirname(os.path.abspath(__file__)) + '/python.so')
branches, slots, events = (ctypes.c_uint8 * 65536).in_dll(library, 'branches'), {}, sys.monitoring.events


def count(code, at, to=0):
    if (code, at, to) not in slots:
        slots[code, at, to] = zlib.crc32(f'{code.co_qualname} {code.co_firstlineno} {at} {to}'.encode()) & 65535
    branches[slots[code, at, to]] += 1


def wrap(function):
    def hooked(*words, **named):
        names = sys._getframe(1).f_globals

        @ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
        def again(data, size):
            sys.monitoring.set_events(0, events.BRANCH | events.PY_START)
            try:
                exec(os.environ.pop('FIRST', ''))
                result = function(*words[:place], ctypes.string_at(data, size), *words[place + 1 :], **named)
                exec(os.environ.get('THEN', ''), dict(names, result=result))
            except BaseException as error:
                if type(error).__name__ != refusal:
                    os.write(2, traceback.format_exc().encode())
                    os.abort()

        library.feed(bytes(words[place]), ctypes.c_size_t(len(words[place])), again)
        return function(*words, **named)

    return hooked


def load(*words, **named):
    result, owner = plain(*words, **named), sys.modules.get(module)
    *path, last = name.split('.')
    for step in path:
        owner = getattr(owner, step, None)
    if hasattr(owner, last):
        setattr(owner, last, wrap(getattr(owner, last)))
        builtins.__import__ = plain
    return result


sys.monitoring.use_tool_id(0, 'fuzz')
sys.monitoring.register_callback(0, events.BRANCH, count)
sys.monitoring.register_callback(0, events.PY_START, count)
plain, builtins.__import__ = builtins.__import__, load
sys.argv[:] = sys.argv[4:]
sys.path.insert(0, os.path.dirname(os.path.abspath(sys.argv[0])))
runpy.run_path(sys.argv[0], run_name='__main__')
