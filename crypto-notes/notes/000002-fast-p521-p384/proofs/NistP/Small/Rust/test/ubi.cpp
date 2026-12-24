// ubi FILE < CALLS: LLVM's interpreter (the library of llubi, unchanged) on many calls.  A line of CALLS is a function and its numbers.
// For each it prints the outcome with undef as zero, the outcome with undef at random and other addresses, and the first message.
#include "Context.h"
#include "llvm/AsmParser/AsmParserContext.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Verifier.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Support/SourceMgr.h"
#include <fcntl.h>
#include <iostream>
#include <sstream>
#include <sys/wait.h>
#include <unistd.h>
using namespace llvm;
struct Notes : ubi::EventHandler {
  std::string kind, text;
  void onImmediateUB(StringRef m) override { kind = "ub"; text = m.str(); }
  void onError(StringRef m) override { kind = "unknown"; text = m.str(); }
  void onUnrecognizedInstruction(Instruction &i) override { kind = "unknown"; raw_string_ostream(text) << i; }
};
static std::string run(Module &m, AsmParserContext &p, Function &f, std::vector<std::string> &w, bool zero, std::string &text) {
  ubi::Context c(m, &p);
  c.setMaxSteps(getenv("STEPS") ? atol(getenv("STEPS")) : 0); c.setMaxStackDepth(4000); c.setVScale(4); c.setMemoryLimit(0);
  c.setDeterministic(zero); c.setUndefValueBehavior(zero ? ubi::UndefValueBehavior::Zero : ubi::UndefValueBehavior::NonDeterministic); c.reseed(7);
  auto pad = c.allocate(zero ? 1 << 16 : (1 << 20) + 37, 1, "pad", 0, ubi::MemInitKind::Zeroed, ubi::MemAllocKind::Global);
  if (!c.initGlobalValues()) return "unknown";
  SmallVector<ubi::AnyValue> args;
  for (auto &a : f.args()) args.push_back(APInt(a.getType()->getIntegerBitWidth(), w.at(1 + a.getArgNo()), 10));
  Notes n; ubi::AnyValue v;
  auto e = c.runFunction(f, args, v, n);
  if (text.empty()) text = n.text;
  if (e.Kind != ubi::ProgramExitInfo::ProgramExitKind::Returned) return n.kind.empty() ? "trap" : n.kind;
  return v.isNone() ? "none" : v.isPoison() ? "poison" : toString(v.asInteger(), 10, false);
}
int main(int, char **argv) {
  LLVMContext x; SMDiagnostic d; AsmParserContext p;
  auto m = parseIRFile(argv[1], d, x, {}, &p);
  std::string broken; raw_string_ostream b(broken);
  if (!m) d.print("", b); else verifyModule(*m, &b);
  dup2(open("/dev/null", O_WRONLY), 2);
  for (std::string l; std::getline(std::cin, l);) {
    std::istringstream s(l); std::vector<std::string> w;
    for (std::string t; s >> t;) w.push_back(t);
    if (!broken.empty() || !m->getFunction(w[0])) { std::cout << "invalid invalid " << broken.substr(0, broken.find('\n')) << std::endl; continue; }
    if (pid_t k = fork()) { int r; waitpid(k, &r, 0); if (r) std::cout << "unknown unknown crash" << std::endl; continue; }
    std::string text, a = run(*m, p, *m->getFunction(w[0]), w, true, text), o = getenv("ONCE") ? a : run(*m, p, *m->getFunction(w[0]), w, false, text);
    for (auto &ch : text) if (ch == '\n' || ch == '\t') ch = ' ';
    std::cout << a << " " << o << " " << text.substr(0, 160) << std::endl;
    _exit(0);
  }
}
