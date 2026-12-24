# build.sh : the Lean programs, into build/. validate is the validator of this page, and supply that of the supply reduction
cd "$(dirname "$0")"; mkdir -p build; N=../../shared/lean-native/build.py; T=systems/lean-validator-trust; S=systems/lean-supply-reduction
for x in Validate:validate Claims:claims Rename:rename; do python3 $N $T ${x%:*}.lean build/${x#*:} || exit 1; done
python3 $N systems/validator-further-theorems Device.lean build/device &&
python3 $N $S ../lean-supply-reduction/Validate.lean build/supply && python3 $N $S ../lean-supply-reduction/ColumnTests.lean build/column_tests --clmul
