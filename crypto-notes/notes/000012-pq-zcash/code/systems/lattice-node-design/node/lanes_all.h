// lane tables of all steps
#include "lanes_authority.h"
#ifdef STOCK
#include "lanes_stock.h"
#else
static void lanes_stock() {}
#endif
static void lanetab() {
  lanes_auth();
  lanes_stock();
}
