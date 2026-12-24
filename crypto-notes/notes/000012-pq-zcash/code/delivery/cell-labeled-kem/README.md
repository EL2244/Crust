# Terms of the delivery bounds

`python3 terms.py` evaluates the bounds of [the page on wrapped ML-KEM](../../../notes/delivery/cell-labeled-kem.md) at the counts of its Sections 2 and 7, with the failure rates of FIPS 203. For the lattice term it takes block sizes from [`lattice_size.py`](../../shared/lattice_size.py) and the price of ML-KEM-1024 from [`lattice_prices.out`](../../shared/lattice_prices.out). Its output is in `terms.out`.
