# without the hand-out rule: versions [eexp-m+1,eexp] with eexp fixed at signing time ts, proof at tp: are labels of
# admitted nodes shown?
E = 4096
adm = 1024  # blocks per epoch; assumed wait from the end of an epoch to admission
for m in (2, 8):
    for delay in (0, 64, 1152, 4096, 3 * 4096):
        live = bad = 0
        for ts in range(10 * E, 11 * E, 8):
            eexp = (ts - 8) // E + m - 1
            tp = ts + delay
            if tp // E > eexp:
                continue
            live += 1
            # the one-epoch node of x, whose label version x shows, is admitted
            bad += any((x + 1) * E + adm <= tp for x in range(eexp - m + 1, eexp + 1))
        print('m', m, 'delay blocks', delay, 'live', live, 'shows an admitted label', bad)
