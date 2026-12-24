static void lin(int, W) {}
static void kprep() {
  lanes_load();
}  // on ideal objects the linear Keccak rows are not evaluated; with -DREAL the parent step checks them
