import Gyre.Records.Quantum.Proof.ScrubWay
/-! # The tags that each move reads -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {T : Table p π} {enc : Use × Digest → Bytes}
  (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- The digests on which a move tests tags. -/
def Tested (T : Table p π) (x : Proc p π) (b : Batch p π) : Move p π → Party p → Digest → Prop
  | .pass _ τ, i, d => (∃ a, τ i = some (.inl a)) ∧ ∃ V, live x = some V ∧
      d = T.hash (.statement (if (place Γ H E x).2 then 3 else 1) b.sid V.V 0)
  | .take _ Q τ, i, d => (∃ a, τ i = some (.inl a)) ∧ ∃ V, live x = some V ∧
      d = T.hash (.statement (if (place Γ H E x).2 then 3 + opens (x.plan Γ H E b V) V.rest else 2) b.sid V.V (T.hash (.body (Q.map (x.duty.who.com.at · i)))))
  | .disclose _ τ, i, d => (∃ a, τ i = some (.inl a)) ∧ d = T.hash (.statement 7 b.sid 0 0)
  | _, _, _ => False
/-- The process at place `n` has moved on and has said the digests in `Y`. -/
def After (t : State p π) (n : ℕ) (x : Proc p π) (Y : Digest → Prop) (t' : State p π) : Prop :=
  ∃ y, t'.procs = t.procs.set n y ∧ Moves x y ∧ ∀ d, Y d → d ∈ y.said
/-- The tags that process `x` reads: those that it makes on `Y`, and those that it tests. -/
def Reads (T : Table p π) (x : Proc p π) (b : Batch p π) (mv : Move p π) (Y : Digest → Prop) (sid : Digest) (i l : ℕ) (d : Digest) : Prop :=
  sid = b.sid ∧ ∃ k, l = x.num x.party ∧ i = x.num k ∧ (x.keys k).isSome ∧ Y d ∨
    i = x.num x.party ∧ l = x.num k ∧ (b.M k).isSome ∧ Tested Γ H E T x b mv k d
theorem w_step {n : ℕ} {x : Proc p π} (b : Batch p π) (mv : Move p π) {t : State p π} (hx : t.procs[n]? = some x) :
    ∃ Y, Way T (Reads Γ H E T x b mv Y) (fun r => After t n x Y r.2) (step enc mat Γ H E n x b mv t) := by
  have same : After t n x (fun _ => False) t := ⟨x, by obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx; simp, .refl x, fun _ => False.elim⟩
  have put {y : Proc p π} (h : Moves x y) {t' : State p π} (e : t'.procs = t.procs.set n y) : After t n x (fun _ => False) t' :=
    ⟨y, e, h, fun _ => False.elim⟩
  have tells {y : Proc p π} {d : Digest} (h : Moves x y) (hd : d ∈ y.said) {t' : State p π} (e : t'.procs = t.procs.set n y) :
      After t n x (· = d) t' := ⟨y, e, h, fun _ e => e ▸ hd⟩
  have tags {d : Digest} {mv : Move p π} : Way T (Reads Γ H E T x b mv (· = d)) Any (tagsOn x b.sid d) :=
    w_tagsOn fun k h => ⟨rfl, k, .inl ⟨rfl, rfl, h, rfl⟩⟩
  unfold step
  generalize hpl : place Γ H E x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · refine ⟨fun _ => False, ?_⟩
    split
    · refine w_seq (w_signedBy ..) fun _ => ?_
      split
      · exact same
      · exact w_seq (w_masked ..) fun _ => same
    · exact same
  · refine ⟨fun _ => False, ?_⟩
    split
    · exact w_map (w_use _) fun _ => same
    · exact same
  · cases locked
    · refine ⟨(· = T.hash (.statement 7 b.sid 0 0)), (w_hash _).bind fun _ e => ?_⟩
      subst e
      exact w_map tags fun _ => tells (y := { x with halted := true, said := _ :: x.said })
        (.of rfl rfl rfl (List.subset_cons_self _ _) rfl fun _ => .inl rfl) List.mem_cons_self rfl
    · exact ⟨fun _ => False, w_seq (w_hash' _) fun _ => same⟩
  · refine ⟨fun _ => False, (w_hash _).bind fun _ e => ?_⟩
    exact w_seq (w_valid fun i a hi h => ⟨rfl, i, .inr ⟨rfl, rfl, hi, ⟨a, h⟩, e⟩⟩) fun _ => same
  · refine ⟨fun _ => False, ?_⟩
    split
    · exact same
    · next h => exact (w_test mat h ..).map fun r hr => put hr rfl
  split
  swap
  · exact ⟨_, same⟩
  rename_i V hh hV
  have lv : live x = some V := by rw [live, hh, hV]; rfl
  have next (y : Proc p π) (h : Moves x y) (W : Seen p) : Moves x { y with seen := some W } :=
    ⟨h.party, h.duty, h.batch, h.said, fun a => ⟨.inr rfl, (h.lock a).2⟩, fun _ _ _ => .inr rfl⟩
  have go (y : Proc p π) (h : Moves x y) (e : Event p) {Q} : Way T Q (fun r => After t n x (fun _ => False) r.2)
      ((fun y => (({} : Sent p π), { t with procs := t.procs.set n y })) <$>
        ((fun d => { y with seen := some ⟨V.D, V.rest ++ [e], d⟩ }) <$> hash (.next V.V e))) :=
    Keyed.Path.map (mid := Moves x) (w_map (w_hash' _) fun _ => next y h _) fun _ hy => put hy rfl
  split
  · refine ⟨fun _ => False, w_seq (Path.mapM _ fun _ _ => w_elim _ trivial fun _ _ => w_hash' _) fun _ => ?_⟩
    split
    · split
      · exact same
      refine w_seq (Path.mapM _ fun _ _ => ?_) fun _ => same
      split
      · split
        · exact w_part ..
        · trivial
      · trivial
    · exact same
  · refine ⟨fun _ => False, ?_⟩
    split
    · split
      · exact go x (.refl x) _
      · exact same
    · exact same
  · refine ⟨fun _ => False, ?_⟩
    split
    · exact w_seq (w_ask (by trivial)) fun _ => go x (.refl x) _
    · exact same
  · cases c
    case echo =>
      refine ⟨(· = T.hash (.statement (if locked then 3 else 1) b.sid V.V 0)), (w_hash _).bind fun _ e => ?_⟩
      subst e
      exact w_map tags fun _ => tells (y := { x with said := _ :: x.said }) (.of rfl rfl rfl (List.subset_cons_self _ _) rfl id) List.mem_cons_self rfl
    all_goals exact ⟨fun _ => False, w_seq (w_hash' _) fun _ => same⟩
  · refine ⟨fun _ => False, (w_hash _).bind fun _ e => ?_⟩
    split
    · refine w_seq (w_valid fun i a hi h => ⟨rfl, i, .inr ⟨rfl, rfl, hi, ⟨a, h⟩, V, lv, by rw [hpl]; exact e⟩⟩) fun _ => ?_
      split
      · exact go x (.refl x) _
      · exact same
    · exact same
  · refine ⟨fun _ => False, w_seq (w_allowed ..) fun _ => ?_⟩
    split
    · split
      · exact Keyed.Path.map (mid := Moves x) (w_map (w_hash' _) fun _ => ⟨rfl, rfl, fun _ => id, fun _ => id, fun _ => ⟨.inr rfl, rfl⟩,
          fun _ _ _ => .inr rfl⟩) fun _ hy => put hy rfl
      · exact same
    · exact same
  · have told (d : Digest) {Q} : Way T Q (Moves x) ((fun e => { x with said := d :: x.said, seen := some ⟨V.D, V.rest ++ [.told], e⟩ }) <$>
        hash (.next V.V .told)) := w_map (w_hash' _) fun _ =>
      next { x with said := d :: x.said } (.of rfl rfl rfl (List.subset_cons_self _ _) rfl id) _
    cases c
    case «show» v note k =>
      refine ⟨(· = T.hash (.statement (if locked then 3 + opens (x.plan Γ H E b V) V.rest else 2) b.sid V.V (T.hash (.body v)))), ?_⟩
      cases x.duty.job <;> refine (w_sharing ..).bind fun _ e => ?_ <;> subst e <;>
        refine w_seq tags fun _ => tells (y := { x with said := _ :: x.said }) (.of rfl rfl rfl (List.subset_cons_self _ _) rfl id)
          List.mem_cons_self ?_ <;> dsimp only <;> split <;> rfl
    case tell v k =>
      refine ⟨fun _ => False, w_seq ((w_sharing ..).imp fun _ _ => trivial) fun d => ?_⟩
      cases x.duty.job
      case reshare =>
        refine w_seq (w_reach ..) fun o => ?_
        cases o
        · exact same
        refine w_seq (Path.each' fun _ => w_elim _ trivial fun _ _ => w_map (w_ask (by trivial)) fun _ => trivial) fun _ =>
          (told d).bind fun y hy => w_seq (w_signGifts ..) fun _ => put hy ?_
        dsimp only; split <;> rfl
      all_goals refine (told d).bind fun y hy => put hy ?_; dsimp only; split <;> rfl
    all_goals exact ⟨fun _ => False, w_seq ((w_sharing ..).imp fun _ _ => trivial) fun _ => same⟩
  · refine ⟨fun _ => False, (Path.each fun i => w_sharing ..).bind fun _ e => ?_⟩
    split
    · refine w_seq (w_valid fun i a hi h => ⟨rfl, i, .inr ⟨rfl, rfl, hi, ⟨a, h⟩, V, lv, by rw [hpl]; exact e i⟩⟩) fun _ => ?_
      split
      · exact same
      refine Path.bind (mid := Moves x) (w_map (w_hash' _) fun _ => next x (.refl x) _) fun y hy => ?_
      split
      · exact w_seq (w_hash' _) fun _ => w_seq (w_hash' _) fun _ => put hy rfl
      · exact put hy rfl
    · exact same
  · exact ⟨_, same⟩
theorem set_cases {α : Type} {L : List α} {n : ℕ} {x y w : α} (hn : L[n]? = some x) (hw : w ∈ L) : w = x ∧ y ∈ L.set n y ∨ w ∈ L.set n y := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hw
  have ln := (List.getElem?_eq_some_iff.1 hn).1
  by_cases e : k = n
  · subst e; exact .inl ⟨Option.some.inj (hk.symm.trans hn), List.mem_of_getElem? (i := k) (by simp [ln])⟩
  · exact .inr (List.mem_of_getElem? (i := k) (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hk))
/-- Each process has moved on, and each new one holds no key. -/
def Grows (t t' : State p π) : Prop := (∀ x ∈ t.procs, ∃ y ∈ t'.procs, Moves x y) ∧ ((∀ x ∈ t.procs, Fit x) → ∀ y ∈ t'.procs, Fit y)
theorem Grows.procs {t t' : State p π} (e : t'.procs = t.procs) : Grows t t' := ⟨fun x h => ⟨x, e ▸ h, .refl x⟩, fun h => e ▸ h⟩
theorem Grows.set {t t' : State p π} {n : ℕ} {x y : Proc p π} (hx : t.procs[n]? = some x) (h : Moves x y) (e : t'.procs = t.procs.set n y) :
    Grows t t' := by
  refine ⟨fun w hw => ?_, fun f w hw => ?_⟩
  · rcases set_cases (y := y) hx hw with ⟨rfl, h'⟩ | h'
    · exact ⟨y, e ▸ h', h⟩
    · exact ⟨w, e ▸ h', .refl w⟩
  · rcases List.mem_or_eq_of_mem_set (e ▸ hw) with h' | rfl
    · exact f w h'
    · exact h.fit (f x (List.mem_of_getElem? hx))
/-- The tags that a move reads, and that the process has said those that it made. -/
def Allowed (T : Table p π) (t : State p π) (mv : Move p π) (Y : Digest → Prop) (sid : Digest) (i l : ℕ) (d : Digest) : Prop :=
  ∃ x b, t.procs[mv.proc]? = some x ∧ x.batch = some b ∧ Reads Γ H E T x b mv Y sid i l d
def Ends (t : State p π) (n : ℕ) (Y : Digest → Prop) (t' : State p π) : Prop :=
  Grows t t' ∧ ∀ x, t.procs[n]? = some x → ∀ d, Y d → ∃ y ∈ t'.procs, Moves x y ∧ d ∈ y.said
theorem w_batch (mv : Move p π) {t : State p π} {x : Proc p π} (hx : t.procs[mv.proc]? = some x) :
    ∃ Y, Way T (Allowed Γ H E T t mv Y) (fun r => Ends t mv.proc Y r.2)
      (x.batch.elim (pure ({}, t)) fun b => step enc mat Γ H E mv.proc x b mv t) := by
  cases hb : x.batch with
  | none => exact ⟨fun _ => False, .procs rfl, fun _ _ _ => False.elim⟩
  | some b =>
    obtain ⟨Y, hY⟩ := w_step (T := T) (enc := enc) mat Γ H E b mv hx
    refine ⟨Y, hY.mono (fun q h => ?_) fun r ⟨y, e, mo, sd⟩ => ⟨.set hx mo e, fun x' hx' d hd => ?_⟩⟩
    · rcases q with _ | q
      · trivial
      · cases q <;> first | trivial | exact ⟨x, b, hx, hb, h⟩
    · cases hx.symm.trans hx'
      exact ⟨y, e ▸ List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1), mo, sd d hd⟩
theorem w_drive [Inhabited π.kem.EK] (keys : Public p.N π) (mv : Move p π) (t : State p π) (hmv : NoDeal mv t) :
    ∃ Y, Way T (Allowed Γ H E T t mv Y) (fun r => Ends t mv.proc Y r.2) (drive enc mat Γ H E keys mv t) := by
  have still {n : ℕ} {t' : State p π} (h : Grows t t') : Ends t n (fun _ => False) t' := ⟨h, fun _ _ _ => False.elim⟩
  unfold drive
  split
  · refine ⟨fun _ => False, w_seq (w_seq (w_elim _ trivial fun _ _ => w_hash' _) fun _ => w_hash' _) fun _ => ?_⟩
    split
    · exact w_seq (w_use _) fun _ => w_seq (w_signOn ..) fun _ => still (.procs rfl)
    · exact still (.procs rfl)
  · exact ⟨fun _ => False, w_map (w_use _) fun _ => still (.procs rfl)⟩
  · refine ⟨fun _ => False, ?_⟩
    split
    exacts [still (.procs rfl), w_seq (w_hash' _) fun _ => w_seq (w_signOn ..) fun _ => still (.procs rfl)]
  · refine ⟨fun _ => False, w_seq (w_enlist ..) fun _ => ?_⟩
    split
    · split
      · exact still (.procs rfl)
      refine w_seq (Path.closed _) fun _ => w_seq (w_ask (by trivial)) fun _ => w_seq (w_signOn ..) fun _ => still ⟨fun x h =>
        ⟨x, List.mem_append_left _ h, .refl x⟩, fun f y hy => ?_⟩
      rcases List.mem_append.1 hy with h | h
      · exact f y h
      · cases List.mem_singleton.1 h; intro i h; cases h
    · exact still (.procs rfl)
  · refine ⟨fun _ => False, w_seq (w_welcome ..) fun _ => ?_⟩
    split
    · refine w_seq (Path.each' fun _ => w_elim _ trivial fun _ _ => w_seq (w_use _) fun _ => w_seq (w_ask (by trivial)) fun _ => trivial) fun _ => ?_
      split
      · exact w_map (w_map (w_signOn ..) fun _ => trivial) fun _ => still (.procs rfl)
      · exact still (.procs rfl)
    · exact still (.procs rfl)
  · exact ⟨fun _ => False, still (.procs rfl)⟩
  · rename_i n mm x e1
    refine ⟨fun _ => False, ?_⟩
    split
    · exact w_map (w_hash' _) fun d => still (.set (y := { x with approved := some d }) e1 (.of rfl rfl rfl (fun _ => id) rfl id) rfl)
    · exact still (.procs rfl)
  · rename_i n M a o x e
    rw [Move.proc, hmv n M a o rfl] at e; cases e
  · exact w_batch mat Γ H E _ (by assumption)
  · exact ⟨fun _ => False, still (.procs rfl)⟩
end Gyre.Records.Typed.Lifted.Scrub
