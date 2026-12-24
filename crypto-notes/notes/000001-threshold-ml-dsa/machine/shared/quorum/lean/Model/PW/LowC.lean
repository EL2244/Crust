import Model.PW.LowA
import Model.PF2.ChalIxA
/-! The jobs after the test. -/
namespace E2E.PW.Lo
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {α β : Type}

theorem cf_zero {js : Option Nat} {g : Nat} (hg : g < 6) (h : cf (sOf js (pos g)) g = 0) : js = some g := by
  have n1 : (1 : FP) ≠ 0 := small_ne 1 (by omega) (by omega)
  have n2 : (1 : FP) + 1 ≠ 0 := fun e => small_ne 2 (by omega) (by omega) ((Semiring.natCast_add (α := FP) 1 1).trans e)
  have sg : sgn g = if g % 2 = 0 then 1 else -1 := if_pos hg
  have ps : pos g = g / 2 := if_pos hg
  have base : cf (3 * pos g) g ≠ 0 := by
    unfold cf cOf
    rw [if_pos (show pos g = 3 * pos g / 3 by omega), if_pos (show 3 * pos g % 3 = 0 by omega), sg]
    split <;> grind
  cases js with
  | none => exact absurd h base
  | some u =>
    have e : sOf (some u) (pos g) = if u / 2 ≤ pos g then 3 * (u / 2) + 1 + u % 2 else 3 * pos g := rfl
    rw [e] at h
    split at h
    · have c : cOf (3 * (u / 2) + 1 + u % 2) = if u % 2 = 0 then 1 else -1 := by
        unfold cOf
        rw [if_neg (show ¬ (3 * (u / 2) + 1 + u % 2) % 3 = 0 by omega)]
        exact ite_congr (propext ⟨fun _ => by omega, fun _ => by omega⟩) (fun _ => rfl) fun _ => rfl
      unfold cf at h
      rw [c, sg] at h
      by_cases p : pos g = (3 * (u / 2) + 1 + u % 2) / 3
      · rw [if_pos p] at h
        by_cases a : g % 2 = 0 <;> by_cases b : u % 2 = 0
        · exact congrArg some (by omega)
        · rw [if_pos a, if_neg b] at h; exact absurd (by grind) n2
        · rw [if_neg a, if_pos b] at h; exact absurd (by grind) n2
        · exact congrArg some (by omega)
      · rw [if_neg p] at h
        by_cases b : u % 2 = 0
        · rw [if_pos b] at h; exact absurd (by grind) n1
        · rw [if_neg b] at h; exact absurd (by grind) n1
    · exact absurd h base

/-- All outputs have the property P when no test passes. -/
def AllT (P : α → Prop) : TP α → Prop
  | .ret a => P a
  | .ask q c => ∀ a, (∀ j s x, q = .inr (.test j s x) → a = .inr (.bit false)) → AllT P (c a)
  | .coin _ c => ∀ b, AllT P (c b)
theorem AllT.supp {P : α → Prop} {T : TP α} (h : AllT P T) {m r} (hr : (T.run (stI O) m).Supp r) : P r.1 := by
  induction T generalizing m with
  | ret a => rw [supp_pure hr]; exact h
  | ask q c ih =>
    obtain ⟨z, hz, hw⟩ := supp_bind hr
    refine ih _ (h z.1 fun j s x e => ?_) hw
    subst e
    exact Only.supp (O := O) (P := fun r : (Y ⊕ TA Tb Y) × Mm => r.1 = .inr (.bit false)) (T := .ret (.inr (.bit false), m)) rfl hz
  | coin d c ih => obtain ⟨z, -, hw⟩ := supp_bind hr; exact ih z (h z) hw
theorem allT_fail {P : α → Prop} : AllT P (Prog.fail : TP α) := fun b => b.elim
theorem AllT.map {P : α → Prop} {f : β → α} {T : TP β} (h : AllT (fun b => P (f b)) T) : AllT P (T.map f) := by
  induction T with
  | ret a => exact h
  | ask q c ih => exact fun a ha => ih a (h a ha)
  | coin d c ih => exact fun b => ih b (h b)
theorem allT_of {P : α → Prop} (h : ∀ a, P a) (T : TP α) : AllT P T := by
  induction T with
  | ret a => exact h a
  | ask q c ih => exact fun a _ => ih a
  | coin d c ih => exact ih
theorem try_all (j s y x c) : AllT (fun ok => ok = true → c = 0) (tryT j s y x c) := by
  unfold tryT; split
  · next e => exact fun _ => e
  · split
    · exact fun q => nomatch q
    · intro a ha
      rw [ha _ _ _ rfl]
      exact fun q => nomatch q
theorem AllT.mono {P Q : α → Prop} (pq : ∀ a, P a → Q a) {T : TP α} (h : AllT P T) : AllT Q T := by
  induction T with
  | ret a => exact pq a h
  | ask q c ih => exact fun a ha => ih a (h a ha)
  | coin d c ih => exact fun b => ih b (h b)
attribute [local irreducible] text partY usePts keyX xorY slice cf sOf tryT eachT liftT askAll in
/-- A key passes at the challenge that opens only. -/
theorem key_open (B V b y i w) (hs : Shape w.codes) (hl : w.Late) :
    AllT (fun r => ∀ g, r.2 = some g → y.js = some g) (serveY B V b y i w) := by
  cases w with
  | psi => exact hl.elim
  | test => exact hl.elim
  | row I => exact fun _ q => nomatch q
  | part I j =>
    simp only [serveY]; split
    · exact AllT.map (allT_of (fun _ _ q => nomatch q) _)
    · intro a _; dsimp only; split
      · exact fun _ q => nomatch q
      · exact allT_fail
  | encResp I j =>
    simp only [serveY]; split
    · exact AllT.map (allT_of (fun _ _ q => nomatch q) _)
    · intro a _; dsimp only; split
      · exact fun _ q => nomatch q
      · exact allT_fail
  | key I g x =>
    have g6 : g < 6 := by
      have a : g < 2 * (nonces I).length := hl
      have b : (nonces I).length ≤ 3 := nonces_le3 hs
      omega
    simp only [serveY]
    refine AllT.map ((try_all ..).mono fun ok p g' q => ?_)
    cases ok with
    | false => exact nomatch q
    | true => cases q; exact cf_zero g6 (p rfl)
  | chk I j ys =>
    simp only [serveY]; split
    · exact allT_fail
    · exact AllT.map (allT_of (fun _ _ q => nomatch q) _)

attribute [local irreducible] partA acc xOf in
theorem part_pub (B : HBat) : partY (pubOf B) = partY B := by funext V I y i j; unfold partY; rfl
theorem text_pub (B : HBat) : text (pubOf B) = text B := by funext V I y i u; unfold text; rw [part_pub]
attribute [local irreducible] text partY usePts keyX xorY slice cf sOf tryT eachT liftT askAll termA acc xOf in
theorem serve_pub (B V b y i w) : serveY (pubOf B) V b y i w = serveY B V b y i w := by
  unfold serveY; rw [part_pub, text_pub]; rfl

def Aft : Job → Prop | .psi .. => False | .test .. => False | _ => True
def back3 (t : S3) (b : Nat) (I : List Nat) : Option Nat → S3
  | some g => ({ t.1 with ret := (back I g).map (b, ·) ++ t.1.ret }, t.2)
  | none => t
def tail2 (l : SL) (b : Nat) (I : List Nat) (r : (AH × Option Nat) × Mm) : Prog Q2 A2 (AH × SL) := match r.1.2 with
  | some g => .ask (.key b I g) fun _ => .ret (r.1.1, { l with m := r.2 })
  | none => .ret (r.1.1, { l with m := r.2 })
theorem serve_some {Q A : Type} {S : Src Q A} {w : Job} (h : Aft w) {sh s b B V κ i y} (hy : (SD.at s b w.codes).bind (·.1.y) = some y) :
    serve S E k sh s b B V κ i w = if ¬ w.Late then Prog.fail else (S.late B V b y i w).map fun r => (r.1, s.back b w.codes r.2) := by
  cases w <;> first | exact h.elim | simp only [serve, hy]
theorem serve_none {Q A : Type} {S : Src Q A} {w : Job} (h : Aft w) {sh s b B V κ i} (hy : (SD.at s b w.codes).bind (·.1.y) = none) :
    serve S E k sh s b B V κ i w = Prog.fail := by
  cases w <;> first | exact h.elim | simp only [serve, hy]
attribute [local irreducible] serveY liftH2 in
theorem low_some {w : Job} (h : Aft w) {l b B V i y} (hy : (SL.at l b w.codes).bind (·.1.y) = some y) :
    lowJob E l b B V i w = (liftH2 ((serveY B V b y i w).via ((rowPool 0).ideal (univ Y)) l.m)).bind (tail2 l b w.codes) := by
  cases w <;> first | exact h.elim | (simp only [lowJob, hy]; rfl)

attribute [local irreducible] serveY firstChalIx in
theorem job_aft {w : Job} (aft : Aft w) : JobSim O E k n w := fun s l t b B V κ i sh h hb hr hs => by
  cases hy : (s.at b w.codes).bind (·.1.y) with
  | none => rw [serve_none aft hy]; exact sim_fail
  | some y =>
    rw [serve_some aft hy]
    split
    · exact sim_fail
    · next c =>
      obtain ⟨⟨φ, u⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 hy
      obtain ⟨-, c2, x, z, a1, a3, r, -⟩ := h.at hb hr hs e1
      obtain ⟨R, r1, r2⟩ := r.old y e2
      have op := key_open B V b y i w (c2 ▸ r.sp) (Classical.not_not.1 c)
      rw [low_some aft (y := y) (by rw [a1]; exact r.y.trans e2), serve_pub]
      refine sim_of ((serveY B V b y i w).run (stI O) l.m) (·.1.1) (fun x => s.back b w.codes x.1.2) (fun x => { l with m := x.2 })
        (fun x => back3 t b w.codes x.1.2) (fun f => evD_map ..) (fun κ' _ F => ?_) fun x _ => ?_
      · rw [ev3_bind, ev3_lift, under_via]
        refine E_congr_supp fun x hx => ?_
        have q := op.supp (O := O) hx
        obtain ⟨⟨a, o⟩, m⟩ := x
        cases o with
        | none => exact ev3_ret ..
        | some g =>
          have hk : t.1.key b w.codes g = some (back3 t b w.codes (some g)).1 := by
            simp only [St3.key, a3, Option.bind_some, r1, ← r2, q g rfl, if_true, back3]
          simp only [tail2, ev3_ask, fun3, hk, run, E_pure, ev3_ret]; rfl
      · obtain ⟨⟨a, o⟩, m⟩ := x
        cases o with
        | none => exact ⟨⟨h.hs, h.vw, h.bats, h.ret, h.kr, h.msgs, h.len, h.cap, h.phs⟩, rfl⟩
        | some g => exact ⟨⟨h.hs, h.vw, h.bats, congrArg (_ ++ ·) h.ret, h.kr, h.msgs, h.len, h.cap, h.phs⟩, rfl⟩

end E2E.PW.Lo
