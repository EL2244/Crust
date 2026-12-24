// approval_forms.cpp: the approval's tables as text. One line a form: kind index, then variable:coefficient pairs.
// The variable nw is the constant 1. Then the claims, and the constants by which Check weighs the parts of a gate.
#include "approval.h"
int main() {
  init();
  Rel r = relAes(3, 7, 2112);
  printf("size %d %d %d %d\n", r.ng, r.nw, r.ncl, r.nmu);
  auto put = [](const char* kind, const vector<Form>& forms) {
    for (size_t i = 0; i < forms.size(); i++) {
      printf("%s %zu", kind, i);
      for (auto t : forms[i]) printf(" %d:%d", t.var, t.c);
      puts("");
    }
  };
  put("in", r.x);
  put("out", r.lin);
  for (size_t q = 0; q < r.cl.size(); q++) printf("claim %d %d\n", r.cl[q], r.mu[q]);
  printf("secret");
  for (int w : r.secwire) printf(" %d", w);
  printf("\nparts %d", EINV[0x21]);
  for (int j = 0; j < 8; j++) printf(" %d %d", SD2[j], SD1[j]);
  puts("");
}
