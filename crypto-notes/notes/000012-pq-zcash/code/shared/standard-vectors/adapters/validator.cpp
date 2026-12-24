#include "../../../systems/logged-design/chain/validator/hashes.h"
#include "../../../systems/logged-design/chain/validator/slh_dsa.h"
#include "lines.h"

int main() {
    auto text = [](int i) { return B((char *)field[i].bytes, field[i].len); };
    s2init();
    while (request()) printf("%d\n", slh(text(2), text(5), text(4), text(6)));
}
