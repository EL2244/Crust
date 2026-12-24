# Paying a debt once: waits and costs

These programs accompany [the page on paying a debt once](../../../notes/wallets/paying-once.md). Run each with `python3`; the `.out` file of the same name is its output.

[`waits.py`](waits.py) is a simulation, with output [`waits.out`](waits.out). It gives the minutes from a user's order until the channel wallet can spend a note that it has just received, under two rules: the note is 100 blocks deep (`final`), or it lies below the default anchor. The order comes ten minutes after the note is mined, on average, and under both rules the servers for private reads lag by 8 to 32 blocks. The chain has no forks.

[`costs.py`](costs.py), with output [`costs.out`](costs.out), counts the room that the page's floor edit and tree edit leave in the two circuits that check the action statement, and the reads and storage of a host that validates from genesis. It takes its sizes from the saved outputs of the recursive design's programs.
