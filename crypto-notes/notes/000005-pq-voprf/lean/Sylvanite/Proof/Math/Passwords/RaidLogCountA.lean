import Sylvanite.Proof.Math.Passwords.RaidDefs
import Sylvanite.Proof.Math.Passwords.HardenStrayLogic
import Sylvanite.Proof.Math.Passwords.TicketsLog
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
/-! What a call does to the record of tested inputs. -/
namespace Sylvanite.Pw.Raid.Count
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par corAfter)
variable [Channel]

theorem cand_mono {a b : Aux} (h : a.tested ⊆ b.tested) (h' : a.used ⊆ b.used) (h'' : a.tried ⊆ b.tried) :
    a.cand.card ≤ b.cand.card := by
  refine Finset.card_le_card fun x hx => ?_
  simp only [Aux.cand, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx ⊢
  exact hx.imp (fun ⟨t, ⟨m, u⟩, e⟩ => ⟨t, ⟨h m, h' u⟩, e⟩) fun e => h'' e

/-- Whatever the answers, the result is in `P`. -/
abbrev S0 {Q R β} (P : β → Prop) (c : Comp Q R β) : Prop := SP (fun _ => 0) (fun _ _ => True) P c 0
theorem any0 {Q R β} (c : Comp Q R β) : S0 (fun _ => True) c := SP.of_cost (Cost.zero _)

variable (pre : Bytes → Bytes) (π : Par)

/-- Why the budget is spent. -/
def Why (bad : Prop) (c : List ℕ) (a : Aux) : Prop :=
  a.spent → bad ∨ π.g < a.cand.card ∨ (π.offline = false ∧ ∃ u ∈ a.used, u.1 ∈ c)

variable {π} in
theorem Why.grow {bad c c' a b} (h : Why π bad c a) (hc : c ⊆ c') (ht : a.tested ⊆ b.tested) (hu : a.used ⊆ b.used)
    (hs : b.spent = a.spent) (hd : a.tried ⊆ b.tried := by exact List.Subset.refl _) : Why π bad c' b := fun e =>
  (h (hs ▸ e)).imp id (.imp (·.trans_le (cand_mono ht hu hd)) fun ⟨o, u, m, x⟩ => ⟨o, u, hu m, hc x⟩)

variable {π} in
theorem Why.recount {bad c a} (h : Why π bad c a) : Why π bad c (a.recount π c) := fun e => by
  simp only [Aux.recount, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true] at e
  rcases e with (e | e) | e
  exacts [h e, .inr (.inl e), .inr (.inr e)]

/-- The budget is spent only for a reason in `Why`. Each tested point was bought with a ticket or belongs to a
corrupt key, and is then in `Off` if offline guesses count. -/
structure CoreL (l : List Triple) (bad : Prop) (Off : List Triple) (f : Uc.Fn) (a : Aux) : Prop where
  why : Why π bad f.corrupt a
  paid : ∃ B, Uc.Fn.Paid pre 1 f l (bought B) ∧
    ∀ p ∈ a.tested, p ∈ B ∨ (p.1 ∈ f.corrupt ∧ (π.offline → p ∈ Off))

structure Same (s t : Uc.Fn × Aux) : Prop where
  keys : t.1.keys = s.1.keys
  held : t.1.held = s.1.held
  sessions : t.1.sessions = s.1.sessions
  answers : t.1.answers = s.1.answers
  corrupt : t.1.corrupt = s.1.corrupt
  used : t.2.used = s.2.used
  tried : t.2.tried = s.2.tried

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {Leak : Type} {M : Model Bytes H} (X : Uc.Simulator M (ef.world ob blank) Leak)

/-- The second half of `CountedS`, if offline guesses count. -/
def Knows (I : X.σ → List ℕ → Prop) : Prop := π.offline → ∀ q t l, I t l →
  (X.step q t).All (fun o => I o.2 (corAfter q l)) ∧ (X.step q t).Cost
    (fun | .inl (.inr (.inr (.own _, _))) => 1 | .inr p => if p.1 ∈ corAfter q l then 1 else 0 | _ => 0)
    (Sum.elim (Sum.elim M.cost fun _ => 1) (fun _ => 0) q)

theorem sp_all {Q R β} {fit} {Φ : β → Prop} {c : Comp Q R β} (h : c.All Φ) : SP (fun _ => 0) fit Φ c 0 := by
  induction h with
  | pure a h => exact h
  | query q k _ ih => exact ⟨le_rfl, fun r _ => ih r⟩
  | sample p k _ ih => exact ih

variable {pre π X} {I : X.σ → List ℕ → Prop}

theorem sim_core (hI : Knows π X I) (q t) {f a c l bad Off} (hc : f.corrupt = corAfter q c) (ht : π.offline → I t c)
    (h : CoreL pre π l bad Off f a) :
    S0 (fun o => (π.offline → I o.2.1 f.corrupt) ∧ Same (f, a) o.2.2 ∧ ∃ new : List Triple,
      (π.offline → new.length ≤ Sum.elim (Sum.elim M.cost fun _ => 1) (fun _ => 0) q) ∧ (∀ p ∈ new, p.1 ∈ f.corrupt) ∧
      CoreL pre π l bad (new ++ Off) o.2.2.1 o.2.2.2) (simA ef ob blank X π false q t (f, a)) := by
  set n := Sum.elim (Sum.elim M.cost fun _ => 1) (fun _ => 0) q
  let w : ((ef.world ob blank).M.E ⊕ (Bytes ⊕ Point)) ⊕ Triple → ℕ := fun x => if π.offline then
    (match x with | .inl (.inr (.inr (.own _, _))) => 1 | .inr p => if p.1 ∈ f.corrupt then 1 else 0 | _ => 0) else 0
  have hw : (X.step q t).Cost w n := by
    cases e : π.offline
    · exact ((Cost.zero _).mono_weight fun x => by simp [w, e]).mono (Nat.zero_le _)
    · refine (hI e q t c (ht e)).2.mono_weight ?_
      rintro ((_ | _ | ⟨_ | _, _⟩) | _) <;> simp [w, e, hc]
  let J (m : ℕ) (s : Uc.Fn × Aux) : Prop := Same (f, a) s ∧ ∃ new : List Triple,
    (π.offline → new.length + m ≤ n) ∧ (∀ p ∈ new, p.1 ∈ f.corrupt) ∧ CoreL pre π l bad (new ++ Off) s.1 s.2
  have down : ∀ {k m s}, J (k + m) s → J m s := fun ⟨x, new, y, z⟩ => ⟨x, new, fun e => by have := y e; omega, z⟩
  have wy : ∀ {g : Uc.Fn} {u : Aux} (p), Why π bad g.corrupt u → Why π bad g.corrupt ((u.test p).recount π g.corrupt) :=
    fun {g u} p h => (h.grow (b := u.test p) (List.Subset.refl _) (List.subset_cons_self ..) (List.Subset.refl _) rfl).recount
  have off : ∀ {m g u} (p : Triple), p.1 ∈ f.corrupt → J ((if π.offline then 1 else 0) + m) (g, u) →
      S0 (fun o => J m o.2) (readOwn ef blank π false p g u) := fun p hp ⟨x, new, y, z, wh, B, pd, ts⟩ =>
    (any0 _).map (fun _ _ => ⟨⟨x.1, x.2, x.3, x.4, x.5, x.6, x.7⟩, p :: new,
      fun e => by have := y e; simp [e] at this ⊢; omega, List.forall_mem_cons.2 ⟨hp, z⟩, wy p wh, B, pd,
      List.forall_mem_cons.2 ⟨.inr ⟨x.corrupt ▸ hp, fun _ => .head _⟩,
        fun r m => (ts r m).imp id (.imp id fun k e => .tail _ (k e))⟩⟩) le_rfl
  have main : S0 (fun o => ∃ m, J m o.2) ((X.step q t).sim (acc ef ob blank π false) (f, a)) := by
    refine SP.sim_idx J ?_ (Cost.zero _) hw ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, [], fun _ => by simp, by simp, h⟩
    rintro ((e | x | p) | p) m ⟨g, u⟩ hu
    · exact SP.map (P := fun _ => True) (m := 0) ⟨le_rfl, fun _ _ => trivial⟩ (fun _ _ => down hu) le_rfl
    · exact (any0 _).map (fun _ _ => down hu) le_rfl
    · refine .ite (fun _ => down hu) fun lk => ?_
      rcases p with ⟨_ | _, _⟩
      · exact off _ (hu.1.corrupt ▸ not_not.1 lk) hu
      · exact (any0 _).map (fun _ _ => down hu) le_rfl
    · simp only [acc]
      split
      · rename_i g' e
        by_cases hp : p.1 ∈ f.corrupt
        · have : g' = g := by
            have : p.1 ∈ g.corrupt := hu.1.corrupt ▸ hp
            simp [Uc.Fn.spend, this] at e; exact e.symm
          subst this
          exact (off p hp (by simpa [w, hp] using hu)).map (fun _ e => e) le_rfl
        · obtain ⟨x, new, y, z, wh, B, pd, ts⟩ := down hu
          have hp' : p.1 ∉ g.corrupt := x.corrupt ▸ hp
          have pd' := pd.spend e
          obtain ⟨tk, rfl⟩ : ∃ tk, g' = { g with tickets := tk } := by
            simp only [Uc.Fn.spend, hp', if_false] at e
            split_ifs at e; cases e; exact ⟨_, rfl⟩
          refine SP.map (m := 0) ((any0 _).map (T := fun o => J m o.2) (fun _ _ =>
            ⟨⟨x.1, x.2, x.3, x.4, x.5, x.6, x.7⟩, new, y, z, wy p wh, p :: B, pd'.forget fun i t => ?_,
            List.forall_mem_cons.2 ⟨.inl (.head _), fun r m => (ts r m).imp (.tail _) id⟩⟩) le_rfl) (fun _ e => e) le_rfl
          simp only [bought, List.countP_cons, hp', not_false_eq_true, and_true, decide_eq_true_eq,
            eq_comm (a := (i, t))]
          exact le_rfl
      · exact down hu
  have ok : S0 (fun o => π.offline → I o.1.2 f.corrupt) ((X.step q t).sim (acc ef ob blank π false) (f, a)) := by
    cases e : π.offline
    · exact (SP.of_cost (Cost.zero _)).mono (by simp)
    · refine (SP.sim (fit := fun _ _ => True) (fun _ => True) (fun _ _ _ => (SP.of_cost (Cost.zero _)).mono
        fun _ _ => ⟨trivial, trivial⟩) (sp_all (hI e q t c (ht e)).1) trivial).mono fun _ x _ => hc ▸ x.1
  exact (ok.and main).map (fun o ⟨i, m, x, new, y, z⟩ => ⟨i, x, new, fun e => by have := y e; omega, z⟩) le_rfl

theorem sim_call (hI : Knows π X I) (q t) {f a c l bad Off} (hc : f.corrupt = corAfter (.inr q : (M.E ⊕ Bytes) ⊕ _) c)
    (ht : π.offline → I t c) (h : CoreL pre π l bad Off f a) :
    S0 (fun o => (π.offline → I o.2.1 f.corrupt) ∧ Same (f, a) o.2.2 ∧ CoreL pre π l bad Off o.2.2.1 o.2.2.2)
      (simA ef ob blank X π false (.inr q) t (f, a)) :=
  (sim_core hI _ t hc ht h).mono fun _ ⟨i, x, new, y, _, wh, B, pd, ts⟩ => ⟨i, x, wh, B, pd, fun p m =>
    (ts p m).imp id (.imp id fun k e => by
      have : new = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 (y e)); simpa [this] using k e)⟩

end Sylvanite.Pw.Raid.Count
