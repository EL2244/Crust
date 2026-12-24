"""The named parts of a binary: name -> (place, length), from image.s, compared with image.bin."""
def parts(d):
    at, b = [], bytearray()
    for l in open(d + '/image.s'):
        l = l.strip()
        if l.startswith('.byte'): b += bytes(map(int, l[5:].split(',')))
        elif l.endswith(':') and l != 'moulin_image:': at.append((l[:-1], len(b)))
    assert b == open(d + '/image.bin', 'rb').read()
    return bytes(b), {n: (a, e - a) for (n, a), (_, e) in zip(at, at[1:] + [('', len(b))])}
