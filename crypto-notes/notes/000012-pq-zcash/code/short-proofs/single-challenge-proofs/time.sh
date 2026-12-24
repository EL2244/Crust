#!/bin/sh
# Times the three wallets and verifiers on one core.
set -e
cd "$(dirname "$0")"
(cd lanes && sh ../common/build.sh wallet.cpp && echo "# lanes" && ./wallet time)
(cd folds && sh ../common/build.sh wallet.cpp && echo "# scalar folds" && ./wallet time)
(cd grid && echo "# grid" && RUSTFLAGS="-C target-cpu=native" cargo run -q --release --bin tests time)
