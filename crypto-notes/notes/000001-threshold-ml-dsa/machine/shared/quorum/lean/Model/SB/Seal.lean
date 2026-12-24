import Model.SB.SealB
namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {s : ISt K} {g : Gh K} {k : KS K} {nk cm : Nat}

theorem Fn.accSeal {cd : Codec} {a th i w m hs} {F : Bytes → RS K → Rat} (hF : ∀ c, Fn (F c)) : Fn (SB.accSeal cd a th i w m hs F) :=
  fn_accSeal hF
theorem U_seal (H : Inv s g) (hc : Calm s) {a : Nat} (ha : a < s.names.length) {th i w ids l} (hn : s.name a = .vk th i w ids l)
    (m : Inner) {hs : List Nat} (hl : ∀ x ∈ hs, Carried s (s.name x)) (hlen : 64 + 64 * hs.length + (g.cd.enc m).length ≤ 2 ^ 25)
    {F : Bytes → RS K → Rat} (hF : ∀ c, Fn (F c)) (Ψ : (BA K × ISt K) × KS K → Rat) (hΨ : ∀ x, 0 ≤ Ψ x) {B : Rat} (hB : 0 ≤ B)
    (IH : ∀ s' c, Ext s g s' g 1 → Calm s' → U s' g k (F c) ≤ Ψ ((.bytes c, s'), k) + B) :
    U s g k (accSeal g.cd a th i w m hs F) ≤ IV nk cm (boxI g.cd true s (.seal a th i w m hs)) k Ψ + B + cCall s :=
  seal_all H hc ha hn m hl hlen hF Ψ hΨ hB IH

end E2E.SB
