import SeedEngine.Witness.GameLasting
import SeedEngine.Proof.HonestPromiseTop
import SeedEngine.Statement.Secrecy
/-! # Controls on hiding

The small setting with one lasting wire. Each premise of `Hides` on reads is needed. A tag shows the lasting value to a party
that reads its point of the mask. A covered place shows it to a party that reads the cover after a pass. -/
noncomputable section
namespace SeedEngine.Witness.Shown
open Common Finset Function Classical Setting Proof.Promise Small
open scoped ENNReal

section Tools
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {α β : Type}

/-- The code of the functionality. -/
def code (X : G.Profile) (M : G.Program → G.Matching) : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func)
  | .inl c => user X c
  | .inr c => adversary M c

/-- All runs of a program on both sides end in `Q`. -/
def Plays (X : G.Profile) (M : G.Program → G.Matching) :
    Prog G.Both (Both.Ans G) α → G.Func → Tb G → (α → G.Func → Tb G → Prop) → Prop
  | .ret a, s, T, Q => Q a s T
  | .draw _ k, s, T, Q => ∀ b, Plays X M (k b) s T Q
  | .ask c k, s, T, Q => Ends (code X M c s) T fun r T' => Plays X M (k r.1) r.2 T' Q

theorem Plays.support {p : Prog G.Both (Both.Ans G) α} {s T Q} (h : Plays X M p s T Q) :
    ∀ r ∈ (lawWith (host X M) p (s, T)).support, Q r.1 r.2.1 r.2.2 := by
  induction p generalizing s T with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) r hr
  | ask c k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact ih _ (Ends.support h b (by cases c <;> exact hb)) r hr

/-- Two programs with results that never agree have two distributions. -/
theorem law_ne {A B : Prog G.Both (Both.Ans G) α} {E : α → Prop}
    (hA : ∀ t, Plays X M A (first t) (fun _ => none) fun a _ _ => E a)
    (hB : ∀ t, Plays X M B (first t) (fun _ => none) fun a _ _ => ¬ E a) : (func X M).law A ≠ (func X M).law B := fun e => by
  have key {P : Prog G.Both (Both.Ans G) α} {E : α → Prop} (h : ∀ t, Plays X M P (first t) (fun _ => none) fun a _ _ => E a) :
      ∀ a ∈ ((func X M).law P).support, E a := fun a ha => by
    obtain ⟨s, hs, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    obtain ⟨t, rfl⟩ := mem_start hs
    exact (h t).support r hr
  obtain ⟨a, ha⟩ := ((func X M).law A).support_nonempty
  exact key hB a (e ▸ ha) (key hA a ha)

theorem Plays.bind {p : Prog G.Both (Both.Ans G) α} {f : α → Prog G.Both (Both.Ans G) β} {s T Q}
    (h : Plays X M p s T fun a s' T' => Plays X M (f a) s' T' Q) : Plays X M (p >>= f) s T Q := by
  induction p generalizing s T with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact Ends.mono h fun r T' e => ih r.1 e

theorem Plays.mono {p : Prog G.Both (Both.Ans G) α} {s T} {Q Q' : α → G.Func → Tb G → Prop} (h : Plays X M p s T Q)
    (k : ∀ a s' T', Q a s' T' → Q' a s' T') : Plays X M p s T Q' := by
  induction p generalizing s T with
  | ret a => exact k _ _ _ h
  | draw l f ih => exact fun b => ih b (h b)
  | ask c f ih => exact Ends.mono h fun r T' e => ih r.1 e

theorem plays_pure {c : G.Both} {f : Both.Ans G c → Prog G.Both (Both.Ans G) α} {s s' T Q} (a) (h : code X M c s = pure (a, s'))
    (k : Plays X M (f a) s' T Q) : Plays X M (call c >>= f) s T Q := by
  show Ends (code X M c s) T _
  rw [h]
  exact k

theorem plays_call {c : G.Both} {f : Both.Ans G c → Prog G.Both (Both.Ans G) α} {s T Q}
    (h : Ends (code X M c s) T fun r T' => Plays X M (f r.1) r.2 T' Q) : Plays X M (call c >>= f) s T Q := h

theorem code_pass {s : G.Func} {i n g e got y rid r B x} (h₁ : s.stand i n = .going rid r) (h₂ : s.records rid = some B)
    (h₃ : B.priv i = some x) (h₄ : B.Allows (s.streams B.req.prog rid) x e) (h₅ : B.first = none) (h₆ : s.made g = none) :
    code X M (.inr (.judge i n (some (g, e, got, y)))) s = pure ((), { s.note rid { B with first := some (g, y) } with
      stand := put s.stand i n (.passed (B.result (s.streams B.req.prog rid) x rid i g got y))
      made := update s.made g (some (B.outputs (s.streams B.req.prog rid) x rid))
      holds := fun j g' => s.holds j g' ∨ (j = i ∧ g' = g) }) := by
  simp only [code, adversary, h₁, h₂, h₃, h₅, Option.elim, h₆, h₄, and_self, if_true, Option.map_none, Option.getD_none]

theorem plays_at {p : Prog G.Both (Both.Ans G) α} {s T Q} (s') (e : s = s') (k : Plays X M p s' T Q) : Plays X M p s T Q := e ▸ k
end Tools

/-- The setting. A party reads out a residue. -/
@[reducible] def R : Setting :=
  { G with Las := fun _ => Unit, lass := fun _ => inferInstance, lasSlot := fun _ _ => (), Read := Z }

instance : R.Chosen := ⟨⟨{0}, rfl⟩⟩

theorem plus_eq : R.plus = ⟨{0}, rfl⟩ := rfl

/-- The wire with the pieces `a t` and, if `las` holds, the lasting wire. -/
def wire (a : Z → Z) (las : Bool) : R.Wire res where
  slot := ()
  piece _ t _ _ := a t
  carried _ _ _ := none
  lasting _ _ _ := if las then some ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => trivial⟩ else none
  const := 0
  piece_mem _ _ _ _ := trivial
  const_mem _ := trivial

/-- The place: a tag, or an open place under a cover. -/
@[reducible] def role : Bool → R.Role res
  | false => .loose {0, 1, 2} ⟨[], [wire 0 true]⟩ none
  | true => .opened {0, 1, 2} ⟨[], [wire (-·) true]⟩ .covered

/-- The program. Its output is the mask or the cover, and a party may read a piece of the cover after a pass. -/
@[reducible] def prog (b : Bool) : R.Program where
  preparers := {0, 1, 2}
  targets := {0, 1, 2}
  round _ := 1
  role _ := role b
  mask _ t := t
  maskSlot _ := ()
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ _ := none
  needs _ _ := True
  out _ _ := some ⟨wire id false, none, ∅⟩
  early _ _ := 0
  late _ t := if b then (t R.plus).getD 0 else 0
  dealers := ∅
  numbers _ := ∅
  weight _ l := l.elim
  bit _ l := l.elim
  factor _ l := l.elim
  side ι := ι.2.elim
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := {0, 1, 2}
  narrow := {0, 1, 2}
  into _ c := match c with
    | .odd _ => some ⟨.id _, fun _ => rfl, fun _ => rfl, 1, fun _ _ => by simp⟩
    | _ => none
  lines := univ.toList
  pair _ := ((), none)
  scale _ _ := 1
  blocks _ := []
  layout _ _ _ := none

/-- The profile. -/
@[reducible] def profile (b : Bool) : R.Profile where
  parse x := some ⟨prog b, x.salt, fun _ _ => x.source⟩
  read _ _ e := some fun | .prog _ => e | _ => 0
  used := {.odd ()}
  rowed := {.odd ()}
  width := 5

/-- The hidden stream is the matched piece. -/
def matching : R.Matching := ⟨fun t _ => t R.plus, 0, 0, 0⟩

variable {b : Bool}

theorem wire_none (a las) (h : R.Hand) (e : R.Replies) :
    (prog b).wire (wire a las) none h e = ∑ U, a (h.t U) + if las then h.las () () else 0 := by
  cases las <;> simp [Program.wire, wire, Points.at]

theorem not_linked : ¬ (prog b).Linked := by simp [Program.Linked]

theorem sealed : (prog b).Sealed := fun p => by cases b <;> trivial

theorem row_none (c o W v l) (h : l ≠ .place ()) : (prog b).row c o W v l = ⟨[], 0⟩ := by
  cases l with
  | claim n => exact n.elim
  | layer j i => exact i.elim0
  | place p => exact absurd rfl h
  | coin b => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow, not_linked], rfl, r.elim]
  | leaves j => rcases c with _ | _ | r; exacts [by simp [Program.row, Program.linkRow], rfl, r.elim]

theorem shape : (prog b).Shape (profile b) where
  preparers := ⟨Subset.refl _, three⟩
  places p := by
    have := sealed (b := b)
    cases b <;> simp [Program.Fitted, Program.Panel, Form.All, Program.Checks, Program.Placed, Program.Opens, Program.span, wire, this]
    exact ⟨.odd (), rfl⟩
  depth := le_rfl
  claims c := c.elim
  outputs _ _ _ k := by cases k; simp [Program.Placed, wire]
  link h := absurd h not_linked
  dealers j hj := absurd hj (notMem_empty _)
  sides ι := ι.2.elim
  wide := ⟨Subset.refl _, three⟩
  narrow := ⟨Subset.refl _, le_trans (by decide : 1 + 1 ≤ 2 * 1 + 1) three⟩
  rowed _ c h := by rcases c with _ | _ | r; exacts [by simp at h, mem_singleton_self _, r.elim]
  lines := ⟨nodup_toList _, fun l => by simp⟩
  blocks c := by simp [Program.Folds]
  folds c o W v s := by
    have this (l : R.Line) : ((prog b).row c o W v l).prods = [] := by
      by_cases h : l = .place ()
      · subst h
        rcases c with _ | _ | r
        exacts [by cases b <;> rfl, by cases b <;> rfl, r.elim]
      · rw [row_none _ _ _ _ _ h]
    rw [if_neg (by simp [Program.Folds])]
    exact .inl (by simp [Program.entries, this])

theorem truth_eq (h : R.Hand) (x e) : (prog b).truth h x e () = h.las () () - ∑ U, h.t U := by
  cases b <;> simp [Program.truth, Program.form, Program.linear, Program.masked, Points.at] <;> erw [wire_none] <;> simp
  ring

theorem sum_eq {t t' : R.Sets → Z} (k : known t = known t') : ∑ U, t U = ∑ U, t' U ↔ t R.plus = t' R.plus := by
  rw [← add_sum_erase _ _ (mem_univ R.plus), ← add_sum_erase _ _ (mem_univ R.plus),
    sum_congr rfl fun U hU => show _ = t' U by simpa [known, ne_of_mem_erase hU] using congrFun k U, add_left_inj]

theorem good : (prog b).Good matching (profile b) := by
  have yes : (prog b).Matched () := by cases b <;> trivial
  refine ⟨shape, fun c W v _ a h l e => ?_, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k l _ _ => ?_,
    ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k l cov => ?_, fun k => absurd sealed k,
    fun k => absurd k not_linked⟩
  · by_cases k : l = .place ()
    · subst k
      rw [sum_eq_single (.place ()) (fun l _ k => by simp [row_none _ _ _ _ _ k, Row.value])
        (fun n => (n (by simp only [mem_filter, mem_univ, true_and]; exact e)).elim)] at h
      simpa using h
    · simp [row_none _ _ _ _ _ k, Row.value]
  · exact ⟨fun a _ k => by simpa [pick, matching] using k () yes, fun m => ⟨m (), rfl, fun _ _ => by simp [pick, matching]⟩⟩
  · rw [truth_eq, truth_eq, l, sub_right_inj, sum_eq k.1]
    rfl
  · refine ⟨fun _ _ _ _ _ ⟨_, _, k⟩ => ?_, fun _ _ _ _ _ _ _ k => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ k => ?_, fun _ => rfl⟩
    all_goals cases b <;> first | rfl | cases k
  · refine ⟨fun p _ => ⟨fun ⟨_, _, k⟩ => (by cases b <;> cases k), by cases b <;> rfl⟩, fun d => ?_⟩
    have open' (e : b = true) : ∑ U, h.t U = ∑ U, h'.t U := by
      subst e
      have := cov () ⟨_, _, rfl⟩ d
      have f : (prog true).Formed () := trivial
      rwa [run_true f le_rfl d, run_true f le_rfl d, truth_eq, truth_eq, l,
        sub_right_inj] at this
    refine ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun j => ?_, fun a s o u k' => ?_⟩
    · cases b
      · rfl
      · simp only [Program.held, (sum_eq k.1).1 (open' rfl)]
    · cases k'
      rw [wire_none, wire_none]
      cases b
      · have := a () ⟨_, _, _, rfl⟩
        rw [truth_eq, truth_eq, l, sub_right_inj] at this
        simpa using this
      · simpa using open' rfl

theorem shields : (prog false).Shields matching := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ => rfl, fun _ _ _ k t => by cases k; cases t⟩

/-- The points of degree 1 with the value `v` and the point zero at holder 0. -/
def points (v : Z) : Fin 4 → Z := res.pts.fill (res.slot ()) {0} v 0

/-- The offer of the values 0 and 1. -/
def offer : R.Offer := ⟨(), (), fun c => c.toNat, fun c => points c.toNat⟩

theorem fair : offer.Fair :=
  ⟨fun _ => ⟨trivial, (Proof.fills _ _ res.pts _ (res.isSlot ()) {0} _ 0).1⟩, fun j hj =>
    ((Proof.fills _ _ res.pts _ (res.isSlot ()) {0} _ 0).2.1 j hj).trans
      ((Proof.fills _ _ res.pts _ (res.isSlot ()) {0} _ 0).2.1 j hj).symm⟩

/-- The request with the salts of holders 1 and 2. -/
def request (a b : Option Dg) : Name := ⟨false, fun j => if j = 1 then a.getD default else b.getD default, default, default, false⟩

/-- A batch of holders 1 and 2 on the input `x`, up to the pass of holder 1. The result is the value that is shown. -/
def named (x : Name) : Prog R.Both (Both.Ans R) Z := do
  let o : Option (Dg × ℕ) ← call (R := Both.Ans R) (.inl (.start 1 x 0))
  let _ ← call (R := Both.Ans R) (.inl (.start 2 x 0))
  let rid := (o.map Prod.fst).getD default
  let _ ← call (R := Both.Ans R) (.inr (.go 1 1))
  let _ ← call (R := Both.Ans R) (.inr (.go 2 1))
  let τ : R.Replies ← call (R := Both.Ans R) (.inr (.show rid {()}))
  let _ ← call (R := Both.Ans R) (.inr (.name rid 0))
  let enter (j : Fin 4) : Prog R.Both (Both.Ans R) R.Replies := do
    let _ ← call (R := Both.Ans R) (.inl (.give j 1 fun _ => ()))
    call (R := Both.Ans R) (.inr (.enter j 1 τ 0))
  let _ ← enter 1
  let _ ← enter 1
  let _ ← enter 2
  let _ ← enter 2
  let _ ← call (R := Both.Ans R) (.inr (.judge 1 1 (some (rid, τ, fun _ => none, 0))))
  pure (τ ())

/-- The same with the known streams and the salts before it. -/
def batch : Prog R.Both (Both.Ans R) Z := do
  let _ ← call (R := Both.Ans R) (.inr (.fix 0))
  let a : Option Dg ← call (R := Both.Ans R) (.inl (.draw 1))
  let a' : Option Dg ← call (R := Both.Ans R) (.inl (.draw 2))
  named (request a a')

/-- The record of the batch. -/
def record (b : Bool) (x : Name) (v : Z) (priv : Fin 4 → Option Z) (stage : ℕ) (given : Fin 4 → ℕ → Option R.Replies) : R.Record :=
  ⟨x, ⟨prog b, x.salt, fun _ _ => x.source⟩, 0, fun _ _ => v, priv, 0, stage, given, fun _ _ => none, fun _ => none, False, none⟩

/-- The state of the functionality after the salts. -/
def state (t : Dg → Z) (v : Z) (y : Fin 4 → Z) (salt : Fin 4 → Option Dg) (stand : Fin 4 → ℕ → R.Stand)
    (entry : Fin 4 → ℕ → Option (Z → Unit)) (went : Fin 4 → ℕ → Option (R.Program × Dg)) (records : Dg → Option R.Record) : R.Func :=
  { first (G := R) t with
    known := some 0, store := fun _ _ => some (v, y), count := update (update 0 1 1) 2 1, salt := salt, stand := stand
    entry := entry, went := went, records := records
    stood := update (update (fun _ _ _ => none) 1 fun _ _ => some (v, y)) 2 fun _ _ => some (v, y) }

theorem sum_streams (t v y salt stand entry went records P rid) :
    ∑ U, (state t v y salt stand entry went records).streams P rid U = t rid := by
  simp [state, first, Func.streams, pick]

theorem enter_record (x v priv n given t a j r e y o u) :
    (record b x v priv n given).enter t a j r e y o u = (0, record b x v priv n (put (G := R) given j r (some e))) := by
  cases b <;> by_cases h : 1 = r <;> simp only [Record.enter, record, h, if_true, if_false] <;> rfl

theorem records_self (t v y salt stand entry went rid) (B : R.Record) :
    (state t v y salt stand entry went (update (fun _ => none) rid (some B))).records rid = some B := by simp [state]

/-- A party is given an entry and enters its next round. -/
theorem enter_plays {t v y salt stand entry went rid x priv given} {j : Fin 4} {r : ℕ} {τ : R.Replies} {T Q}
    (hj : j ∈ ({0, 1, 2} : Finset (Fin 4))) (hs : stand j 1 = .going rid r) (hp : priv j = some 0) (hr : r ≤ 2)
    (k : ∀ entry e, (r = 2 → e = τ) → Q 0 (state t v y salt (put (G := R) stand j 1 (.going rid (r + 1))) entry went
      (update (fun _ => none) rid (some (record b x v priv 1 (put (G := R) given j r (some e)))))) T) :
    Plays (profile b) (fun _ => matching) (do
      let _ ← call (R := Both.Ans R) (.inl (.give j 1 fun _ => ()))
      call (R := Both.Ans R) (.inr (.enter j 1 τ 0)))
      (state t v y salt stand entry went (update (fun _ => none) rid (some (record b x v priv 1 given)))) T Q := by
  refine plays_pure () rfl ?_
  show Ends (adversary (fun _ => matching) (.enter j 1 τ 0) _) T fun r T' => Q r.1 r.2 T'
  have hp' : (record b x v priv 1 given).priv j = some 0 := hp
  simp only [adversary, state, hs, put_self, update_self, hp']
  rw [if_pos ⟨hj, hr, hr⟩]
  intro u
  simp only [enter_record, Func.note, update_idem]
  exact k _ _ fun e => by subst e; rfl

theorem allows {x v priv given} {u : R.Sets → Z} {τ : R.Replies} (hτ : τ () = v - ∑ U, u U)
    (hg : ∀ j : Fin 4, j = 1 ∨ j = 2 → (given j 1).isSome ∧ given j 2 = some τ) : (record b x v priv 1 given).Allows u 0 τ := by
  have pub : (prog b).pub τ = (prog b).pub ((record b x v priv 1 given).run u 0) := funext fun p => by
    cases b
    · rfl
    · have f : (prog true).Formed () := trivial
      show τ () = (prog true).run _ _ _ 1 ()
      rw [run_true f le_rfl le_rfl, truth_eq]
      exact hτ
  refine ⟨id, le_rfl, pub, fun j hj hc r h₁ h₂ => ?_, nofun, fun c => c.elim, fun k => absurd k not_linked, fun _ _ _ => trivial⟩
  obtain ⟨g₁, g₂⟩ := hg j (by fin_cases j <;> simp [record] at hj hc ⊢)
  obtain rfl | rfl : r = 1 ∨ r = 2 := by have : r ≤ 2 := h₂; omega
  · obtain ⟨e, k⟩ := Option.isSome_iff_exists.1 g₁
    exact ⟨e, k, rfl⟩
  · exact ⟨τ, g₂, pub⟩

/-- What holder 1 may read after its pass, for the stored value `v`, the hidden streams `t` and the shown value `τ`. -/
def After (b : Bool) (t : Dg → Z) (v τ : Z) (s : R.Func) : Prop := ∃ rid, τ = v - t rid ∧
  ((outcome (s.stand 1 1)).bind fun o => (o.held () true).map (·.point)) = some (points (t rid) 1) ∧
  peeked s 1 1 true = some (if b then t rid else 0)

theorem named_plays (t : Dg → Z) (v : Z) (y : Fin 4 → Z) (x : Name) (salt : Fin 4 → Option Dg) (h₁ : salt 1 = some (x.salt 1))
    (h₂ : salt 2 = some (x.salt 2)) (T) : Plays (profile b) (fun _ => matching) (named x)
      (state t v y salt (fun _ _ => .idle) (fun _ _ => none) (fun _ _ => none) fun _ => none) T fun τ s _ => After b t v τ s := by
  have c₁ : (update (update 0 1 1) 2 1 : Fin 4 → ℕ) 1 = 1 := by simp
  have c₂ : (update (update 0 1 1) 2 1 : Fin 4 → ℕ) 2 = 1 := by simp
  refine plays_call ?_
  simp only [code, user]
  rw [if_pos ⟨by simp, h₁, trivial, by simp [state], nofun, fun _ _ _ _ _ _ => rfl⟩]
  intro rid T₁ k₁ _
  refine ends_pure.2 ?_
  rw [if_pos ⟨rfl, rfl⟩]
  refine plays_at (state t v y (update salt 1 none) (put (G := R) (fun _ _ => .idle) 1 1 (.joined rid)) (fun _ _ => none)
    (fun _ _ => none) (update (fun _ => none) rid (some (record b x v (update (fun _ => none) 1 (some 0)) 0 fun _ _ => none))))
    (by simp only [state, c₁]; rfl) (plays_call ?_)
  simp only [code, user]
  rw [if_pos ⟨by simp, by simp [state, h₂], trivial, by simp [state], nofun, fun _ _ _ _ _ _ => rfl⟩]
  intro rid' T₂ k₂ g₂
  obtain rfl := g₂.eq k₁ k₂
  refine ends_pure.2 ?_
  simp only [state, update_self, Option.getD_some]
  rw [if_pos ⟨rfl, by simp [record]⟩]
  obtain ⟨priv, hp⟩ : ∃ priv : Fin 4 → Option Z, priv = update (update (fun _ => none) 1 (some 0)) 2 (some 0) := ⟨_, rfl⟩
  have joined (n g) : (record b x v priv n g).Joined := fun j _ hj => by fin_cases j <;> simp [hp, record] at *
  refine plays_at (state t v y (update (update salt 1 none) 2 none)
    (put (G := R) (put (G := R) (fun _ _ => .idle) 1 1 (.joined rid')) 2 1 (.joined rid')) (fun _ _ => none) (fun _ _ => none)
    (update (fun _ => none) rid' (some (record b x v priv 0 fun _ _ => none))))
    (by simp only [state, Func.note, update_idem, c₂, hp]; rfl) ?_
  dsimp only [Option.map, Option.getD]
  refine plays_pure () (by simp only [code, adversary, state, put_ne (G := R) _ _ (by decide : ¬ ((1 : Fin 4) = 2 ∧ 1 = 1)), put_self,
    update_self, if_pos (joined _ _)]; rfl) ?_
  refine plays_pure () (by simp only [code, adversary, put_ne (G := R) _ _ (by decide : ¬ ((2 : Fin 4) = 1 ∧ 1 = 1)), put_self,
    update_self, if_pos (joined _ _)]; rfl) ?_
  obtain ⟨stand, went, s₁, s₂, w₁, e⟩ : ∃ (stand : Fin 4 → ℕ → R.Stand) (went : Fin 4 → ℕ → Option (R.Program × Dg)),
      stand 1 1 = .going rid' 1 ∧ stand 2 1 = .going rid' 1 ∧ went 1 1 = some (prog b, rid') ∧
      stand = put (G := R) (put (G := R) (put (G := R) (put (G := R) (fun _ _ => .idle) 1 1 (.joined rid')) 2 1 (.joined rid')) 1 1
        (.going rid' 1)) 2 1 (.going rid' 1) ∧
      went = put (G := R) (put (G := R) (fun _ _ => none) 1 1 (some (prog b, rid'))) 2 1 (some (prog b, rid')) :=
    ⟨_, _, by simp [put], by simp [put], by simp [put], rfl, rfl⟩
  refine plays_at (state t v y (update (update salt 1 none) 2 none) stand (fun _ _ => none) went
    (update (fun _ => none) rid' (some (record b x v priv 0 fun _ _ => none)))) (by rw [e.1, e.2]; rfl) ?_
  clear e
  refine plays_pure (fun _ => v - t rid') (congrArg (fun a => pure (a, _)) (funext fun p => ?_)) ?_
  · simp only [state, update_self]
    rw [dif_pos ⟨joined _ _, mem_singleton_self _, le_rfl, by cases b; exacts [.inl ⟨_, _, _, rfl⟩, .inr ⟨_, _, _, rfl⟩],
      1, 0, by simp [record, hp]⟩]
    exact (truth_eq ..).trans (congrArg (v - ·) (sum_streams ..))
  refine plays_pure () (s' := state t v y (update (update salt 1 none) 2 none) stand (fun _ _ => none) went
    (update (fun _ => none) rid' (some (record b x v priv 1 fun _ _ => none)))) ?_ ?_
  · simp only [code, adversary, state, update_self]
    rw [if_pos ⟨joined _ _, Nat.zero_lt_one⟩]
    simp only [Func.note, record, update_idem, Pi.zero_apply, ite_self]
    rfl
  refine .bind (enter_plays (r := 1) (by decide) s₁ (by simp [hp]) (by decide) fun _ e₁ _ => ?_)
  refine .bind (enter_plays (r := 2) (by decide) (by simp [put]) (by simp [hp]) (by decide) fun _ e₂ h₂ => ?_)
  refine .bind (enter_plays (r := 1) (by decide) (by simp [put, s₂]) (by simp [hp]) (by decide) fun _ e₃ _ => ?_)
  refine .bind (enter_plays (r := 2) (by decide) (by simp [put]) (by simp [hp]) (by decide) fun entry e₄ h₄ => ?_)
  obtain rfl := h₂ rfl
  obtain rfl := h₄ rfl
  refine plays_pure () (code_pass (rid := rid') (r := 3) (x := 0) (by simp [state, put]) (records_self ..) (by simp [record, hp])
    (allows (congrArg (v - ·) (sum_streams ..).symm) (by rintro _ (rfl | rfl) <;> simp [put])) rfl rfl) ?_
  refine ⟨rid', rfl, ?_, ?_⟩
  · simp only [put_self, outcome, Option.bind_some, Record.result, record, Option.map_some]
    rw [wire_none]
    exact congrArg (fun a => some (points a 1)) ((add_zero _).trans (sum_streams ..))
  · simp only [peeked, Func.note, state, w₁, Option.bind_some, update_self, if_true]
    rw [if_pos ⟨_, rfl, rfl⟩]
    cases b
    · rfl
    · simp [Program.held, Func.streams, pick, first, plus_eq]

theorem batch_plays (t : Dg → Z) (v : Z) (y : Fin 4 → Z) : Plays (profile b) (fun _ => matching) batch
    { first (G := R) t with store := fun _ _ => some (v, y) } (fun _ => none) fun τ s _ => After b t v τ s := by
  refine plays_pure () rfl (plays_call ?_)
  simp only [code, user]
  rw [if_pos ⟨by decide, rfl⟩]
  intro a
  refine plays_call ?_
  simp only [code, user]
  rw [if_pos ⟨by decide, rfl⟩]
  intro a'
  exact named_plays t v y _ (update (update (fun _ => none) 1 (some a)) 2 (some a')) (by simp [request]) (by simp [request]) _

/-- The offer, the batch, and a last call `c` whose answer is tested against the shown value. -/
def reading (c : R.Both) (E : Z → Both.Ans R c → Prop) : R.Offering Prop := do
  let _ ← call (R := Two (Both.Ans R) fun _ => Unit) (.inr offer)
  let τ ← batch.via fun d => call (R := Two (Both.Ans R) fun _ => Unit) (.inl d)
  E τ <$> call (R := Two (Both.Ans R) fun _ => Unit) (.inl c)

theorem reading_plays {c E} (k : Bool) (t : Dg → Z) {Q : Prop → Prop}
    (h : ∀ τ s T, After b t k.toNat τ s → Ends (code (profile b) (fun _ => matching) c s) T fun r _ => Q (E τ r.1)) :
    Plays (profile b) (fun _ => matching) ((reading c E).via (choosing k)) (first t) (fun _ => none) fun a _ _ => Q a := by
  have stored : Store.put (G := R) (fun _ _ => none) () () (k.toNat : Z) (points k.toNat) =
      fun _ _ => some ((k.toNat : Z), points k.toNat) := by
    rw [Store.put, if_pos ⟨rfl, fair.1 k⟩]
    funext _ _
    simp
  simp only [reading, via_bind, via_call, via_via, via_map, choosing, if_pos fair, via_self]
  refine plays_pure () (s' := { first (G := R) t with store := fun _ _ => some ((k.toNat : Z), points k.toNat) })
    (by rw [← stored]; rfl) ?_
  exact .bind ((batch_plays t _ _).mono fun τ s T a => h τ s T a)

theorem points_inj {a a' : Z} (h : points a 1 = points a' 1) : a = a' := by
  have u : IsUnit (res.pts.phi (res.slot ()) {0} (res.pts.x 1)) := by
    rw [Points.phi, prod_singleton]
    exact (res.pts.apart 1 0 (by decide)).mul (res.isSlot () 0).ringInverse
  simpa [points, Points.fill, u.ne_zero] using h

/-- The claim `Hides` for programs that may read results. -/
def HidesResults : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X ∧ y.prog.Shields (M y.prog)) → ∀ (α : Type) (A : G.Offering α),
    (func X M).law (A.via (choosing false)) = (func X M).law (A.via (choosing true))

/-- The claim `Hides` with no premise on late reads and outputs with an address. -/
def HidesUnshielded : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) → ∀ (α : Type) (A : G.Offering α),
    A.Calls (fun | .inl (.inl (.result ..)) => true | _ => false) 0 →
      (func X M).law (A.via (choosing false)) = (func X M).law (A.via (choosing true))

/-- **A result shows the lasting value under a tag.** -/
theorem results_show : ¬ HidesResults := fun h => by
  have result (s : R.Func) : code (profile false) (fun _ => matching) (.inl (.result 1 1)) s = pure (outcome (s.stand 1 1), s) := by
    simp only [code, user]; cases s.stand 1 1 <;> rfl
  refine law_ne (E := id) (fun t => reading_plays false t (Q := id) ?_) (fun t => reading_plays true t (Q := Not) ?_)
    (h R (Subset.refl _) (profile false) (fun _ => matching) (fun x y k => by cases k; exact ⟨good, shields⟩) Prop
      (reading (.inl (.result 1 1)) fun τ o => (o.bind fun o => (o.held () true).map (·.point)) = some (points (-τ) 1)))
  all_goals
    rintro _ s T ⟨rid, rfl, e, -⟩
    rw [result]
  · exact e.trans (by simp)
  · exact fun k => by simpa [eq_sub_iff_add_eq] using points_inj (Option.some.inj (e.symm.trans k))

/-- **A late read shows the lasting value under a cover.** -/
theorem late_shows : ¬ HidesUnshielded := fun h => by
  refine law_ne (E := id) (fun t => reading_plays false t (Q := id) ?_) (fun t => reading_plays true t (Q := Not) ?_)
    (h R (Subset.refl _) (profile true) (fun _ => matching) (fun x y k => by cases k; exact good) Prop
      (reading (.inl (.peek 1 1 true)) fun τ o => o = some (-τ))
      (by simp [reading, batch, named, Prog.Calls, call, bind, Prog.bind, pure, Prog.via, Functor.map]))
  all_goals rintro _ s T ⟨rid, rfl, -, e⟩
  · exact e.trans (by simp)
  · exact fun k => by simpa [eq_sub_iff_add_eq] using Option.some.inj (e.symm.trans k)

end SeedEngine.Witness.Shown
