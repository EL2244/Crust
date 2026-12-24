// mock side of lanes and blocks (included in namespace mk)
static void lanes_load() {
  laneinit();
  if (C.p->pa) {
    memcpy(PF[au::CA_], C.p->pa, 8 * NR);
    memcpy(PF[au::CA_ + 1], C.p->pb, 8 * NR);
  } else memset(PF, 0, sizeof PF);
  laneread(C.p->id);
}
static W mac(int i) {
  if (i == au::M0) lanes_load();
  lanev = [](const Sw&, int l, int r) { return LV[l * LS + r]; };
  return W{MXV[i]};
}  // output 0 is the first lane access of a step
