import Gyre.Records.Proof.TypedTools
/-! # Moves that extend a transcript: common parts -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

/-- The extractor's last steps: the digests of the new view and of the new name. -/
def tail (pub : Public p.N π) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (g : Tables p π) (n : ℕ) (f : Face p π) (sid : Digest)
    (d : Desk p π) (r : Rec p π) (e : Option (Event p)) (a : Option (Label p π.bare)) : Desk p π := match e with
  | none => d
  | some e =>
    let v := g.2 (.hash (.next f.V e)); let r₁ := r.next pub mat Γ H E g (.hash (.next f.V e))
    let d₁ : Desk p π := { d with core := r₁.1, faces := d.faces.set n { f with V := v } }
    a.elim d₁ fun a =>
      let k := g.2 (.hash (.key a.bare.key.1 a.bare.key.2))
      let r₂ := (r₁.next pub mat Γ H E g (.hash (.key a.bare.key.1 a.bare.key.2))).next pub mat Γ H E g (.hash (.name sid v k))
      { d₁ with core := r₂.1, names := d.names ++ [⟨f.party, g.2 (.hash (.name sid v k)), a.bare.key.1, a.bare.key.2, f.duty.who, f.duty.purpose,
        f.duty.committee, g.2 (.hash (.name sid v k)), f.duty.who.com.Fit⟩] }
theorem law2_follow (F : Fine Γ z z' enc enc₀) {c₀ ap r₀} (B : Books g z enc enc₀ c₀ ap r₀ b d.book b₀) (e : d.core = r.1) {n f sid old y' W W'}
    (hy : t.procs[n]? = some y') (hW : old.script = some W) (hW' : y'.script = some W') :
    law2 Γ H E g z enc₀ (follow z' mat Γ H E n f sid old) d (t, b₀) = .pure (((), tail z.public mat Γ H E g n f sid d r W'.rest[W.rest.length]?
      ((t.disk.filter (·.1 = y'.party)).map (·.2.1))[old.names.length]?), t, b₀) := by
  unfold follow tail
  rw [law2_bind, law2_status hy, PMF.pure_bind]
  simp only [hW, hW']
  cases W'.rest[W.rest.length]? with
  | none => rfl
  | some ev =>
    dsimp only
    rw [law2_bind, law2_hash F B e, PMF.pure_bind, law2_bind, law2_setFace, PMF.pure_bind]
    cases ((t.disk.filter (·.1 = y'.party)).map (·.2.1))[old.names.length]? with
    | none => rfl
    | some a =>
      dsimp only
      rw [law2_bind, law2_own F (r := r.next z.public mat Γ H E g (.hash (.next f.V ev))) ((calm_hash _).bind fun _ => calm_hash _) (by exact B) rfl, PMF.pure_bind]
      rfl
variable {σ : Drawn p π} {ap : Approvals p} {n : ℕ} {x : Proc p π} {y : Records.Proc p π.bare} {f : Face p π} {B : Batch p π} {a : Below p π} {M₀ sp V W}
theorem Twins.push {v e} (T : Twins g z σ ap r n x y f) (hb : x.batch = some B) (J : Joined g ap r.1 x y f B a)
    (hV : x.seen = some V) (hW : y.script = some W) (hv : r.1.script v = some (a, W.push e)) (he : ∀ m, e = .message m → Backed ap x m) :
    Twins g z σ ap r n { x with seen := some ⟨V.D, V.rest ++ [e], v⟩ } { y with script := some (W.push e) } { f with V := v } := by
  obtain ⟨h, -⟩ | ⟨V', W', h₁, h₂, -, hD, hr, -⟩ := J.seen
  · rw [hV] at h; cases h
  rw [hV] at h₁; rw [hW] at h₂; cases h₁; cases h₂
  refine ⟨T.1, T.2, T.duty, T.member, T.nonce, T.face, T.same, T.objected, T.approved, fun h => by simp [hb] at h, fun B' h => ?_,
    T.seated, T.keyed⟩
  cases hb.symm.trans h
  refine ⟨a, J.listing, J.job, J.members, J.listed, J.within, J.own, .inr ⟨_, _, rfl, rfl, hv, hD, by simp [Script.push, hr], rfl, fun W' m q => ?_⟩, J.said⟩
  exact he m (by simpa using (List.append_inj' (congrArg Script.rest q) rfl).2)
theorem Joined.say {c : Core p π} {w w₀} (J : Joined g ap c x y f B a) (hw : c.get w = Option.some (.claim a w₀))
    (hl : ∀ W m, w₀ = .vouch (Script.push W (.message m)) → Backed ap x m) :
    Joined g ap c { x with said := w :: x.said } { y with said := w₀ :: y.said } f B a :=
  ⟨J.listing, J.job, J.members, J.listed, J.within, J.own, J.seen, .cons ⟨hw, hl⟩ J.said⟩
theorem Twins.say {w w₀} (T : Twins g z σ ap r n x y f) (hb : x.batch = some B) (J : Joined g ap r.1 x y f B a)
    (hw : r.1.get w = some (.claim a w₀)) (hl : ∀ W m, w₀ = .vouch (Script.push W (.message m)) → Backed ap x m) :
    Twins g z σ ap r n { x with said := w :: x.said } { y with said := w₀ :: y.said } f :=
  ⟨T.1, T.2, T.duty, T.member, T.nonce, T.face, T.same, T.objected, T.approved, fun h => by simp [hb] at h, fun B' h => by
    cases hb.symm.trans h; exact ⟨a, J.say hw hl⟩, T.seated, T.keyed⟩
variable (Γ H E g z) in
/-- What is known of a process that runs its program. -/
structure Active (r : Rec p π) (s : State p π) (d : Desk p π) (t : Records.State p π.bare) (n : ℕ) (x : Proc p π)
    (y : Records.Proc p π.bare) (f : Face p π) (B M₀ sp V W) : Prop extends Here g z r s d t n x y f B M₀ sp where
  live : x.halted = false ∧ y.halted = false
  seen : x.seen = some V ∧ y.script = some W
  script : r.1.script V.V = some ((y.job, M₀), W)
  same : W.D = V.D ∧ W.rest = V.rest ∧ f.V = V.V
  backed : ∀ W' m, W = Script.push W' (.message m) → Backed s.approved x m
  shape : shape Γ H E (y.job, M₀) W = ((place Γ H E x).2, opens (x.plan Γ H E B V) V.rest)
  place : Records.place Γ H E t y = place Γ H E x
theorem Active.mono {d'} (A : Active Γ H E g z r s d t n x y f B M₀ sp V W) (L : Later r r') (e : d'.faces = d.faces) :
    Active Γ H E g z r' s d' t n x y f B M₀ sp V W :=
  ⟨A.toHere.mono L e, A.live, A.seen, L.grows.script A.script, A.same, A.backed, A.shape, A.place⟩
def runs : Move p π → Prop
  | .parts .. | .sums .. | .coin _ | .vouch _ | .pass .. | .release _ | .take .. | .message .. => True
  | _ => False
/-- The extractor's part of a move of a running process. -/
def running (z' : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
    (n : ℕ) (x : Face p π) (sid : Digest) (old : Records.Sent p π.bare) (m : ℕ) (locked : Bool) (shown : ℕ) : Move p π → Ex p π (Sent p π)
  | .parts _ g => do
    let _ ← own z' mat Γ H E ((List.range m).mapM fun k => (g k).elim (pure 0) fun G => hash (.group x.V (numbers x.duty.who.com G)))
    plain <$> move (.parts n g)
  | .vouch _ => do let _ ← own z' mat Γ H E (vouching locked sid x.V); plain <$> move (.vouch n)
  | .sums _ o => do let _ ← move (.sums n o); follow z' mat Γ H E n x sid old; pure {}
  | .coin _ => do let _ ← move (.coin n); follow z' mat Γ H E n x sid old; pure {}
  | .message _ m σ => do
    if ← own z' mat Γ H E (allowed enc x.duty.who x.approved (x.duty.committee, x.duty.key.2.2) m σ) then
      let _ ← move (.message n m); follow z' mat Γ H E n { x with approved := σ.bind fun _ => x.approved } sid old
    pure {}
  | .release _ => do
    let o ← move (.release n)
    let _ ← own z' mat Γ H E (sharing locked shown sid x.V o.values)
    follow z' mat Γ H E n x sid old
    if (x.duty.job matches .reshare ..) ∧ (o.sigs x.party).isSome then own z' mat Γ H E (signGifts enc x.party x.duty sid x.V o.parcels)
    else pure (plain o)
  | .pass _ τ => do
    let y ← own z' mat Γ H E (vouching locked sid x.V)
    let _ ← move (.pass n (← own z' mat Γ H E (proofs enc x.duty.who (fun _ => y) τ))); follow z' mat Γ H E n x sid old; pure {}
  | .take _ P τ => do
    let y ← own z' mat Γ H E (each p.N fun i => sharing locked shown sid x.V (P.map (x.duty.who.com.at · i)))
    let _ ← move (.take n P (← own z' mat Γ H E (proofs enc x.duty.who y τ))); follow z' mat Γ H E n x sid old; pure {}
  | _ => pure {}
theorem active (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {mv : Move p π} (hm : runs mv)
    (step : ∀ x y f B M₀ sp V W, Active Γ H E g z r s d t mv.proc x y f B M₀ sp V W →
      Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (step enc mat Γ H E mv.proc x B mv s) (b, r))
        (law2 Γ H E g z enc₀ (running z' enc mat Γ H E mv.proc f B.sid (status t y) #V.D (place Γ H E x).2 (opens (x.plan Γ H E B V) V.rest) mv) d (t, b₀))) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (drive enc mat Γ H E z.public mv s) (b, r)) (law2 Γ H E g z enc₀ (mimic z' enc mat Γ H E mv) d (t, b₀)) := by
  refine enter h (by cases mv <;> first | exact hm.elim | trivial) fun x y f B M₀ sp A => ?_
  have stay : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (pure (({} : Sent p π), s)) (b, r)) (law2 Γ H E g z enc₀ (pure {}) d (t, b₀)) :=
    Coupled.pure (.inr ⟨rfl, h⟩)
  have hh := A.twins.same.2.2.2.2.2.2.2
  have hb : d.core.batch B.sid = some (y.job, M₀) := h.core ▸ A.joined.batch
  rcases hl : x.halted with _ | _
  · rcases A.joined.seen with ⟨e, e'⟩ | ⟨V, W, e, e', k, q₁, q₂, q₃, q₄⟩
    · cases mv <;> first | exact hm.elim | (simp only [Typed.step, act, hl, e, e', hh]; rw [law2_bind, law2_get, PMF.pure_bind]; exact stay)
    · have sh := shape_eq (H := H) (E := E) F A.twins A.joined A.batch e q₁ q₂
      have := step x y f B M₀ sp V W ⟨A, ⟨hl, hh.trans hl⟩, ⟨e, e'⟩, k, ⟨q₁, q₂, q₃⟩, q₄, sh, place_eq F.blind A.twins A.share⟩
      cases mv <;> first | exact hm.elim | (
        simp only [act, hh, hl, e']; rw [law2_bind, law2_get, PMF.pure_bind]; simp only [hb, sh, q₁]
        simp only [running, status, hh, hl, e'] at this ⊢; exact this)
  · cases mv <;> first | exact hm.elim | (simp only [Typed.step, act, hl, hh]; rw [law2_bind, law2_get, PMF.pure_bind]; exact stay)
theorem none_after {γ : Type} (l : List γ) : l[l.length]? = none := by simp
/-- After a move below that changes nothing, the extractor finds nothing to follow. -/
theorem follow_stays (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (A : Active Γ H E g z r s d t n x y f B M₀ sp V W) (f') :
    law2 Γ H E g z enc₀ (follow z' mat Γ H E n f' B.sid (status t y)) d (t, b₀) = .pure (((), d), t, b₀) := by
  rw [law2_follow F h.books h.core A.hy A.seen.2 A.seen.2, none_after]; rfl
theorem law2_moved {mv o t' b₁} {k : Records.Sent p π.bare → Ex p π α} (hc : lawR g z (Records.drive enc₀ Γ H E mv t) b₀ = .pure ((o, t'), b₁)) :
    law2 Γ H E g z enc₀ (move mv >>= k) d (t, b₀) = law2 Γ H E g z enc₀ (k o) d (t', b₁) := by rw [law2_bind, law2_move, hc, PMF.pure_map, PMF.pure_bind]
/-- The process stays where it is. -/
theorem stays (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (A : Active Γ H E g z r s d t n x y f B M₀ sp V W) {mv o} (f')
    (hc : lawR g z (Records.drive enc₀ Γ H E mv t) b₀ = .pure ((o, t), b₀)) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (.pure ((({} : Sent p π), s), b, r))
      (law2 Γ H E g z enc₀ (do let _ ← move mv; follow z' mat Γ H E n f' B.sid (status t y); pure {}) d (t, b₀)) := by
  rw [law2_moved hc, law2_bind, follow_stays F h A, PMF.pure_bind]
  exact alike_pure fun _ => ⟨rfl, h⟩
/-- The process takes in one event, and holds the approval `k` afterwards. -/
theorem goes (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (A : Active Γ H E g z r s d t n x y f B M₀ sp V W) {mv e o} (k)
    (hk : k = x.approved ∨ k = none) (he : ∀ m, e = .message m → Backed s.approved x m)
    (hc : lawR g z (Records.drive enc₀ Γ H E mv t) b₀ = .pure ((o, { t with procs := t.procs.set n { y with script := some (W.push e) } }), b₀)) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (.pure ((({} : Sent p π),
      { s with procs := s.procs.set n { x with approved := k, seen := some ⟨V.D, V.rest ++ [e], g.2 (.hash (.next V.V e))⟩ } }),
      b, r.next z.public mat Γ H E g (.hash (.next V.V e))))
      (law2 Γ H E g z enc₀ (do let _ ← move mv; follow z' mat Γ H E n { f with approved := k } B.sid (status t y); pure {}) d (t, b₀)) := by
  rw [law2_moved hc, law2_bind, law2_follow F h.books h.core (List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.hy).1) A.seen.2 rfl,
    PMF.pure_bind]
  simp only [Script.push, List.getElem?_concat_length, none_after, tail, Option.elim_none]
  rw [A.same.2.2]
  refine alike_pure fun nb => ⟨rfl, ?_⟩
  have L := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps r (.hash (.next V.V e))
  have h' := h.hash F _ nb
  have T := (A.twins.mono L).push A.batch (A.joined.mono L.grows) A.seen.1 A.seen.2
    (get_next h'.good (L.grows.script A.script) (hash_logged F h.good _ nb)) he
  obtain ⟨f₁, f₂, f₃, f₄, f₅, -⟩ := T.face
  exact h'.set ⟨T.1, T.2, T.duty, T.member, T.nonce, ⟨f₁, f₂, f₃, f₄, f₅, rfl⟩, T.same, T.objected,
    fun v hv => T.approved v (by rcases hk with rfl | rfl; exacts [hv, by cases hv]), T.idle, fun B' q => (T.joined B' q).imp fun _ J =>
      ⟨J.listing, J.job, J.members, J.listed, J.within, J.own, J.seen, J.said⟩, T.seated, T.keyed⟩ A.share
end Gyre.Records.Typed
