"""A parser with a planted fault, which the fuzzer must find."""


def parse(b):
    return b[b[3]] if len(b) > 4 and b[0] > 200 and b[1] < 9 and b[2] & 3 == 1 else 0


if __name__ == '__main__':
    import control

    control.parse(b'honest input')
