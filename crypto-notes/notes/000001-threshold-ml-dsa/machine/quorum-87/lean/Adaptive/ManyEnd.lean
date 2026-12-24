import Adaptive.ManyLog
import Adaptive.ManyDef
/-! The end of the game with a list of signatures. -/
namespace Threshold.Moulin.Adaptive
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.PM Fields MM Spec Classical Orc

theorem gives_each {Q A α β : Type} {O : Q → A} {f : α → Prog Q A β} {g : α → β} (h : ∀ a, Gives O (f a) (g a)) :
    ∀ l : List α, Gives O (l.mapM f) (l.map g)
  | [] => rfl
  | a :: l => by rw [mapM_cons']; exact (h a).bind ((gives_each h l).map _)
theorem mapM_after {Q A α β γ : Type} (f : α → Prog Q A β) (g : β → γ) : ∀ l : List α, l.mapM (fun a => (f a).map g) = (l.mapM f).map (·.map g)
  | [] => rfl
  | a :: l => by
    rw [mapM_cons', mapM_cons', mapM_after f g l]
    simp only [Prog.map, bind_bind, Prog.bind, List.map_cons]
theorem budget_each {Q A α β : Type} {c : Q → Nat} {f : α → Prog Q A β} {k : Nat} (h : ∀ a, Budget c (f a) k) :
    ∀ l : List α, Budget c (l.mapM f) (k * l.length)
  | [] => trivial
  | a :: l => by rw [mapM_cons']; exact ((h a).bind fun _ => budget_map (budget_each h l) _).mono (by rw [List.length_cons, Nat.mul_succ]; omega)
theorem all_split : ∀ l : List (Option Bool), ind (l.all (· != some false)) ≤
    ind ((l.map fun r => some (r == some true)).all (· != some false)) + ind (decide (none ∈ l)) := fun l => by
  by_cases n : none ∈ l
  · rw [decide_eq_true n, ind_true]
    have := ind_le_one (l.all (· != some false))
    have := ind_nonneg ((l.map fun r => some (r == some true)).all (· != some false))
    grind
  · rw [decide_eq_false n, ind_false, Rat.add_zero, List.all_map]
    cases e : l.all (· != some false) with
    | false => exact ind_nonneg _
    | true =>
      rw [List.all_eq_true.2 fun x m => ?_]
      have := List.all_eq_true.1 e x m
      rcases x with _ | _ | _
      · exact absurd m n
      · cases this
      · rfl
/-- wonM under any premise. -/
noncomputable def wonG {σ τ : Type} (m : Machine XQ σ) (verify : Bytes → Bytes → Bytes → Orc (Option Bool)) (pre ok : Prop) (o : Many)
    (s : State σ τ) : Orc Bool :=
  if s.2.1.flag then .ret true
  else if pre ∧ s.2.1.Born m o.1.nat ∧ o.2.2.Nodup ∧ ok then (o.2.2.mapM fun x => verify o.1.nat o.2.1.nat x.nat).map (·.all (· != some false))
  else .ret false
theorem wonM_eq {σ τ : Type} (m : Machine XQ σ) (y ok o) (s : State σ τ) : wonM m y ok o s = wonG m y (¬ s.2.1.NoGood s.1) ok o s := by
  unfold wonM wonG; congr
theorem strict_leG {D R σ τ : Type} (mc : Machine XQ σ) (st : State σ τ → D → Orc (R × State σ τ)) (s : State σ τ) (B : Prog D R Many)
    (pre : State σ τ → Prop) (ok : Many → State σ τ → Prop) {m l : Nat} (hl : ∀ o s, ok o s → o.2.2.length ≤ l)
    (h : Budget (fun _ => 1) (B.via st s) m) : chance st s (fun o s => wonG mc Fips.verify (pre s) (ok o s) o s) B ≤
      chance st s (fun o s => wonG mc Orc.strict (pre s) (ok o s) o s) B + ((m + 905 * l + 57 : Nat) : Rat) / 2 ^ 528 ∧
    Budget (fun _ => 1) ((B.via st s).bind fun r => wonG mc Orc.strict (pre r.2) (ok r.1 r.2) r.1 r.2) (m + 905 * l) := by
  unfold chance
  generalize B.via st s = X at h
  have bd : ∀ o s, ok o s → Budget (fun _ => 1) (o.2.2.mapM fun x => Fips.verify o.1.nat o.2.1.nat x.nat) (905 * l) := fun o s a =>
    (budget_each (fun _ => verify_budget ..) _).mono (Nat.mul_le_mul_left _ (hl o s a))
  constructor
  · let vs : Many × State σ τ → Orc (List (Option Bool)) := fun r =>
      if ok r.1 r.2 then r.1.2.2.mapM fun x => Fips.verify r.1.1.nat r.1.2.1.nat x.nat else .ret []
    have b := none_le (X.bind fun r => (vs r).map fun v => ((r.1.2.2.zip v).find? (·.2 = none)).map fun y => (r.1.1.nat, r.1.2.1.nat, y.1.nat))
      (m + 905 * l) (h.bind fun r => budget_map (by simp only [vs]; split; exact bd _ _ ‹_›; trivial) _)
    refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.le_trans (lazy_le_of_under E2E.PF.univ_ne
      (X.bind fun r => (vs r).map fun v => decide (none ∈ v)) _ [] ind ind fun O _ => ?_) b))
    · unfold Dist.Pr
      rw [E_run_bind, E_run_bind, E_run_bind, ← E_add]
      refine E_mono _ fun r => ?_
      have z : 0 ≤ (((vs r.1).map fun v => decide (none ∈ v)).run (lazy (univ Y)) r.2).E fun u => ind u.1 := E_nonneg _ fun _ => ind_nonneg _
      simp only [wonG]
      split
      · exact PF2.Bk.le_add_of Rat.le_refl z
      · split
        · next c =>
          simp only [vs, if_pos c.2.2.2, Orc.strict, mapM_after, E_run_map]
          rw [← E_add]
          exact E_mono _ fun v => all_split v.1
        · exact PF2.Bk.le_add_of Rat.le_refl z
    · rw [bind_bind, under_bind, under_bind]
      refine E_mono _ fun r => ?_
      obtain ⟨g, hg⟩ := axiomOfChoice fun x : Octets => (verify_noCoin r.1.1.nat r.1.2.1.nat x.nat).gives O
      by_cases c : ok r.1 r.2
      · simp only [vs, if_pos c]
        rw [gives_under ((gives_each hg _).map _), under_bind, gives_under ((gives_each hg _).map _)]
        cases e : (r.1.2.2.zip (r.1.2.2.map g)).find? (·.2 = none) with
        | none =>
          rw [decide_eq_false fun n => ?_]
          · exact E_nonneg _ ind_nonneg
          · obtain ⟨x, m, q⟩ := List.mem_map.1 n
            exact List.find?_eq_none.1 e (x, g x) (by rw [List.zip_map_right, List.zip_eq_zipWith]; simpa using ⟨x, m, rfl, rfl⟩) (decide_eq_true q)
        | some y =>
          have q : g y.1 = none := by
            have a := List.mem_of_find?_eq_some e
            rw [List.zip_map_right, List.zip_eq_zipWith] at a
            simp only [List.zipWith_self, List.map_map, List.mem_map] at a
            obtain ⟨x, -, rfl⟩ := a
            exact of_decide_eq_true (List.find?_some (p := fun z : Octets × Option Bool => decide (z.2 = none)) e)
          simp only [Option.map_some]
          rw [gives_under ((hg y.1).map _), q]
          exact ind_le_one _
      · simp only [vs, if_neg c]
        exact Rat.le_trans (le_of_eq' (under_ret O false ind)) (E_nonneg _ ind_nonneg)
  · refine h.bind fun r => ?_
    unfold wonG
    split
    · trivial
    · split
      · next c => simp only [Orc.strict, mapM_after]; exact budget_map (budget_map (bd _ _ c.2.2.2) _) _
      · trivial
theorem strict_leM {D R σ τ : Type} (mc : Machine XQ σ) (st : State σ τ → D → Orc (R × State σ τ)) (s : State σ τ) (B : Prog D R Many)
    (ok : Many → State σ τ → Prop) {m l : Nat} (hl : ∀ o s, ok o s → o.2.2.length ≤ l) (h : Budget (fun _ => 1) (B.via st s) m) :
    chance st s (fun o s => wonM mc Fips.verify (ok o s) o s) B ≤
      chance st s (fun o s => wonM mc Orc.strict (ok o s) o s) B + ((m + 905 * l + 57 : Nat) : Rat) / 2 ^ 528 ∧
    Budget (fun _ => 1) ((B.via st s).bind fun r => wonM mc Orc.strict (ok r.1 r.2) r.1 r.2) (m + 905 * l) := by
  simp only [wonM_eq]
  exact strict_leG mc st s B _ ok hl h

theorem cut_flat {c : Nat} (c0 : 0 < c) : ∀ l : List Bytes, (∀ x ∈ l, x.length = c) →
    tab (l.flatten.length / c) (fun i => (l.flatten.drop (c * i)).take c) = l
  | [], _ => by simp [tab]
  | x :: l, h => by
    have a := h x List.mem_cons_self
    have ih := cut_flat c0 l fun y m => h y (List.mem_cons_of_mem _ m)
    rw [List.flatten_cons, List.length_append, a, Nat.add_div_left _ c0, tab, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.mul_zero, List.drop_zero, List.take_left' a]
    refine congrArg (x :: ·) (Eq.trans (List.map_congr_left fun i _ => ?_) ih)
    show ((x ++ l.flatten).drop (c * (i + 1))).take c = _
    rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' a]
theorem valid_len {O : Bytes → Y} {E k M σ} (h : Gives O (verifyProg E k M σ) true) : σ.length = 4627 := by
  unfold verifyProg at h
  split at h
  · cases h
  · next e => unfold sigW1 at e; split at e; exact And.left ‹_›; cases e
theorem allV_gives {O : Bytes → Y} {E k M} : ∀ l : List Bytes, (∀ x ∈ l, Gives O (verifyProg E k M x) true) → Gives O (allV E k M l) true
  | [], _ => rfl
  | x :: l, h => (h x List.mem_cons_self).bind ((allV_gives l fun y m => h y (List.mem_cons_of_mem _ m)).map (true && ·))
theorem nat_inj {a b : Octets} (h : a.nat = b.nat) : a = b := (List.map_inj_right fun _ _ e => Fin.ext e).1 h
/-- All signatures of o are distinct and valid under k. -/
def Valid (O : Bytes → Y) (E : Env) (k : Key) (o : Many) : Prop := o.2.2.Nodup ∧ ∀ s ∈ o.2.2, Gives O (verifyProg E k o.2.1.nat s.nat) true
section
variable {O : Bytes → Y} {E : Env} {k : Key} {o : Many} (h : Valid O E k o)
include h
theorem Valid.cut : cutS (pack o).2.2.nat = o.2.2.map Octets.nat := by
  rw [show (pack o).2.2.nat = (o.2.2.map Octets.nat).flatten from List.map_flatten]
  exact cut_flat (by decide) _ fun x m => let ⟨s, a, e⟩ := List.mem_map.1 m; e ▸ valid_len (h.2 s a)
theorem Valid.shaped {l : Nat} (a : o.2.2 ≠ []) (b : o.2.2.length ≤ l) :
    Shaped l (pack o).2.2.nat ∧ Gives O (allV E k o.2.1.nat (cutS (pack o).2.2.nat)) true := by
  unfold Shaped
  rw [h.cut]
  exact ⟨⟨st_isBytes_nat _, List.pairwise_map.2 (h.1.imp fun n e => n (nat_inj e)), fun e => a (List.map_eq_nil_iff.1 e), by rwa [List.length_map]⟩,
    allV_gives _ fun x m => let ⟨s, c, e⟩ := List.mem_map.1 m; e ▸ h.2 s c⟩
end
/-- ok gives the end G of the model. -/
def Meets (G : End) (l : Nat) (ok : Many → State Lang.Store Reqs → Prop) : Prop := ∀ o s, ok o s → o.2.2.length ≤ l ∧ ∀ O E k, Valid O E k o →
  Gives O (G.ver E k o.2.1.nat (pack o).2.2.nat) true ∧ (0 < G.need (pack o).2.2.nat → ¬ Covers s o.1.nat o.2.1.nat (G.need (pack o).2.2.nat))
theorem more_ne {σ : Type} {l o} {s : State σ Reqs} (h : More l o s) : o.2.2 ≠ [] := fun e =>
  h.2 ⟨[], .nil, by rw [e]; exact Nat.le_refl _, nofun⟩
theorem meets_many (l : Nat) : Meets (many l) l (More l) := fun o s a => ⟨a.1, fun O E k h => by
  have c := h.shaped (more_ne a) a.1
  simp only [many, if_pos c.1]
  exact ⟨c.2, fun _ => by rw [h.cut, List.length_map]; exact a.2⟩⟩
theorem meets_one : Meets .one 1 (More 1) := fun o s a => ⟨a.1, fun O E k h => by
  obtain ⟨pk, M, l⟩ := o
  match l, a, h with
  | [], a, _ => exact absurd rfl (more_ne a)
  | [x], a, h => exact ⟨by simpa only [pack, List.flatten_singleton, End.one] using h.2 x List.mem_cons_self, fun _ => a.2⟩
  | _ :: _ :: _, a, _ => exact absurd a.1 (by simp)⟩
theorem meets_single : Meets single 2 fun o _ => Twin o := fun o s ⟨a, b, e, q⟩ => ⟨by rw [e]; exact Nat.le_refl _, fun O E k h => by
  have c := h.shaped (l := 2) (by rw [e]; nofun) (by rw [e]; exact Nat.le_refl _)
  refine ⟨?_, fun z => absurd z (Nat.lt_irrefl 0)⟩
  simp only [single]
  rw [if_pos ⟨c.1, a.nat, b.nat, by rw [h.cut, e]; rfl, Sig.Encode.sigC_congr (by simp only [Octets.nat, ← List.map_take, q])⟩]
  exact c.2⟩

theorem many_leG {code Rep E pad Ω w x h0 z b gs fs u v} {Z : Size} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) {t : Reqs} {G l ok} (hG : Meets G l ok) (o : Many)
    (hc : ¬ Coll b.1.ro → ∀ c k M, Count c (RLaunched z.U z.s k M) → Covers (x.W, w, t) k.pk M c)
    {τ : Type} (j : τ) {pre pr : Prop} [Decidable pr] (hq : pre → ¬ Coll b.1.ro → pr) :
    (under Ω (onto (askE E pad) (wonG (codeMachine code) Orc.strict pre (ok o (x.W, w, t)) o (x.W, w, j)))).E ind ≤
      (under Ω ((if pr then AX.up (rforgedN G E (forgery (pack o) x.s) z.U z.s) else .ret false).via (boxPA codec Z.k Z.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  have n : ∀ r : Bool × BK, 0 ≤ ind r.1 + ind (decide (Coll r.2.1.ro)) := fun r => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)
  simp only [wonG, h.rel.flag, Bool.false_eq_true, if_false]
  split
  · next c =>
    obtain ⟨g, hg⟩ := axiomOfChoice fun s : Octets => (show NoCoin (Orc.strict o.1.nat o.2.1.nat s.nat) from
      (verify_noCoin ..).bind fun _ => trivial).gives (oracleOf Ω E pad)
    rw [gives_under (gives_onto (gives_askE Ω E pad) ((gives_each hg _).map _))]
    cases e : (o.2.2.map g).all (· != some false) with
    | false => exact E_nonneg _ n
    | true =>
    obtain ⟨k1, k2⟩ := born (o := pack o) h.rel c.2.1
    have k2 : (forgery (pack o) x.s).1.pk = o.1.nat := k2
    obtain ⟨v1, v2⟩ := (hG _ _ c.2.2.2).2 (opsOf Ω E).H E _ ⟨c.2.2.1, fun s m => strict_gives Ω hE hp _ _ _ (k2 ▸ hg s)
      (bne_iff_ne.1 (List.all_eq_true.1 e _ (List.mem_map_of_mem m)))⟩
    have lose : ∀ a : Bool, Coll b.1.ro → ind true ≤ ind a + ind (decide (Coll b.1.ro)) := fun a q => by
      rw [decide_eq_true q, Rat.add_comm]; exact PF2.Bk.le_add_of Rat.le_refl (ind_nonneg _)
    split
    · unfold rforgedN
      rw [up_via]
      split
      · obtain ⟨b', q⟩ := liftB_gives codec Z.k Z.r v1 b
        exact Rat.le_trans (PF2.Bk.le_add_of Rat.le_refl (ind_nonneg _)) (le_of_eq' (gives_under q fun r => ind r.1 + ind (decide (Coll r.2.1.ro))).symm)
      · next d =>
        rw [via, under_ret]
        exact lose _ (byContradiction fun a => d ⟨k1, fun y => v2 y.1 (k2 ▸ hc a _ _ _ y)⟩)
    · next hb =>
      rw [via, under_ret]
      exact lose _ (byContradiction fun a => hb (hq c.1 a))
  · exact Rat.le_trans (le_of_eq' (under_ret Ω false ind)) (E_nonneg _ n)
theorem many_le {code Rep E pad Ω w x h0 z b gs fs u v} {Z : Size} (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
    (h : RelA code Rep E pad Ω w x h0 z b gs fs u v) {t : Reqs} {G l ok} (hG : Meets G l ok) (o : Many)
    (hc : ¬ Coll b.1.ro → ∀ c k M, Count c (RLaunched z.U z.s k M) → Covers (x.W, w, t) k.pk M c) :
    (under Ω (onto (askE E pad) (wonM (codeMachine code) Orc.strict (ok o (x.W, w, t)) o (x.W, w, t)))).E ind ≤
      (under Ω ((if BorneA z.U z.s then AX.up (rforgedN G E (forgery (pack o) x.s) z.U z.s) else .ret false).via (boxPA codec Z.k Z.r) b)).E
        fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  rw [wonM_eq]
  exact many_leG hE hp h hG o hc t fun c a => borneA (h.borne a c)
end Threshold.Moulin.Adaptive
