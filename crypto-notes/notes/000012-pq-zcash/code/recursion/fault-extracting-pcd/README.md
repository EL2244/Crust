# Extracting a single fault: costs

`costs.py` computes the lower bounds in Section 9 of [the page](../../../notes/recursion/fault-extracting-pcd.md): the additions for one gate under encryption, the factor $M$ lost to the batch argument, and the additions for one verification. It sets them beside the core-SVP cost of plain LWE at the same parameters.

Run it with `python3 costs.py`. Its output is in `costs.out`.
