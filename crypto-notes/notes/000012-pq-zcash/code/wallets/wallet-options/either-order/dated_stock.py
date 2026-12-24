# Dated stock on an intact host: missed payments and refills per payment.
# Windows of 28.4 days, 32 leaves a refill; one payment in ten follows the last within minutes; the user skips one refill in five.
# New firmware changes every name, and so empties the stock.
import collections
import random

WINDOW, BATCH, YEARS = 28.4, 32, 6


def fill(stock, w, recent):
    "Spread a batch over the windows from w on, more in the first two."
    left, want, j = BATCH, max(2, min(16, 2 * recent + 2)), 0
    while left:
        add = min(left, max(0, (want if j < 2 else max(1, want // 2)) - stock[w + j]))
        stock[w + j] += add
        left -= add
        j += 1


def run(rate, update_days, seeds, allowed=0.8):
    paid = missed = refills = 0
    for seed in range(seeds):
        r, stock, times, t, build = random.Random(seed), collections.Counter(), [], 0, 0
        fill(stock, 0, 1)
        while True:
            t += r.expovariate(rate / 365) if r.random() > 0.1 else r.random() * 0.02
            if t > YEARS * 365:
                break
            if update_days and t // update_days > build:
                build = t // update_days
                stock.clear()
            w = int((t + 5) / WINDOW)  # the window of the last epoch, five days ahead
            paid += 1
            times.append(t)
            if stock[w]:
                stock[w] -= 1
            else:
                missed += 1
            # Look ahead three times the mean of the last gaps, from 2 to 12 windows.
            gap = (t - times[max(0, len(times) - 5)] + WINDOW) / min(5, len(times))
            ahead = min(12, max(2, int(3 * gap / WINDOW) + 1))
            low = stock[w] < 2 or any(stock[w + j] == 0 for j in range(1, ahead + 1))
            if low and r.random() < allowed:
                fill(stock, w, sum(t - x < WINDOW for x in times[-40:]))
                refills += 1
    return round(100 * missed / paid, 1), round(refills / paid, 2)


if __name__ == "__main__":
    print("payments a year: (% missed, refills a payment) with no updates, and with one every six months")
    for rate in (1, 4, 12, 52, 365):
        seeds = 400 if rate < 100 else 60
        print(rate, run(rate, 0, seeds), run(rate, 182.5, seeds))
