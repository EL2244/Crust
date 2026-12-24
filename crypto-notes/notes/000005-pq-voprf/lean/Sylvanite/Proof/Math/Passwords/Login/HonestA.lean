import Sylvanite.Proof.Math.Passwords.Login.Alw
import Sylvanite.Spec.Passwords.LoginStory
import Sylvanite.Spec.Passwords.World
/-! The honest run succeeds when the OPRF works and no hashes collide: common steps. -/
namespace Sylvanite.Pw.Login
open Final Recover
variable {K St SK α β : Type}

/-- Fixed functions, and the sets of sessions and hashed strings of a run. -/
structure Run (K St SK : Type) where
  shape : Bytes → Option Shape
  keys : List (Both K SK)
  f : Bytes → Block
  hard : Stretch → Bytes → Bytes → Bytes
  F : Both K SK → Bytes → Bytes → Bytes
  Sess : St → K → (tag x req : Bytes) → Prop
  Resp : SK → (tag req resp : Bytes) → Prop
  Dom : Bytes → Prop

namespace Run
variable (W : Run K St SK)

def G : ∀ q : Call K St SK, q.Ans → Prop
  | .block s, r => r = W.f s ∧ W.Dom s
  | .rand n, r => r.length = n
  | .hard c a y, r => r = W.hard c a y
  | .oprf (.blind k t x), r => (∃ b ∈ W.keys, b.pk = k) ∧ t.length < 1024 ∧ x.length = num(digestBytes) → ∃ req st, r = some (req, st) ∧ W.Sess st k t x req ∧ req.length < 2 ^ 32 ∧
      ∀ b ∈ W.keys, b.pk = k → ∀ h ∈ W.shape b.kref, h.minReq ≤ req.length ∧ req.length ≤ h.maxReq
  | .oprf (.evaluate sk t req), r => (∃ b ∈ W.keys, b.sk = sk ∧ ∃ st x, W.Sess st b.pk t x req) →
      ∃ resp, r = some resp ∧ W.Resp sk t req resp ∧ ∀ b ∈ W.keys, b.sk = sk → ∀ h ∈ W.shape b.kref, resp.length = h.resp
  | .oprf (.finalize st resp), r => ∀ b ∈ W.keys, ∀ t x req, W.Sess st b.pk t x req → W.Resp b.sk t req resp →
      r = some (W.F b t x)
  | _, _ => True

/-- No two hashed strings collide. -/
def Inj : Prop := ∀ s s', W.Dom s → W.Dom s' → first num(digestBytes) (W.f s) = first num(digestBytes) (W.f s') → s = s'

abbrev Ok (c : Party K St SK α) (Φ : α → Prop) := Ends W.G true c Φ
abbrev h := hashF W.f

theorem fixes : Fixes W.G W.f W.hard := ⟨fun _ _ h => h.1, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem hash (n l fs) : W.Ok (hash n l fs) (· = W.h n l fs) := Ends.hash W.fixes ..
theorem len48 (l fs) : (W.h num(digestBytes) l fs).length = num(digestBytes) := length_hashF _ (by decide) ..
theorem spend {r name t n c} (ht : Tables.Room t r) (hn : n ≤ 2) (k) :
    W.Ok (spend r name t.now (t.full && k) n c t.quota) fun _ => True := by
  obtain ⟨q, hq⟩ := ht.2.2 (W.h 16 "quota" [name]) n hn
  exact .step (W.hash ..) (.step (.lift hq) (.step (.check (by simp [ht.2.1])) (.pure trivial)))

end Run
end Sylvanite.Pw.Login
