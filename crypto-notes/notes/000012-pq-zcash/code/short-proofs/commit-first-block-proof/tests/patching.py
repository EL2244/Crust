# patching.py : edits of C++ source that match tokens and ignore layout and comments
import re


def read(path):
    return re.sub(r'[ \t]*//.*', '', open(path).read())


def pattern(text):
    tokens = re.findall(r'\w+|\S', text)
    out = re.escape(tokens[0])
    for a, b in zip(tokens, tokens[1:]):
        out += (r'\s+' if a[-1].isalnum() and b[0].isalnum() else r'\s*') + re.escape(b)
    return re.compile(out)


def replace(source, old, new, count=None):
    """Replaces every match of old, of which there must be count, or at least one."""
    out, n = pattern(old).subn(lambda _: new, source)
    assert n == count if count else n, (old[:60], n)
    return out


def span(source, start, end):
    i = pattern(start).search(source).start()
    return i, pattern(end).search(source, i).start()


def cut(source, start, end, new):
    """Replaces the text from start up to the next match of end."""
    i, j = span(source, start, end)
    return source[:i] + new + source[j:]
