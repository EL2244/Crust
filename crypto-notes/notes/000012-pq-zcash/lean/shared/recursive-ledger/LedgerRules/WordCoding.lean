import LedgerRules.CoresTypedClosure
import LedgerRules.ByteAdversariesLemmas
import LedgerRules.SortRoundedAnchors
/-! One coding of terms as 256-bit words, and Exp.Hon for the four cores of InFamily, on all runs without a stolen disk, hostile moves in. -/
set_option linter.unusedVariables false
set_option exponentiation.threshold 300
namespace LedgerRules.Law
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TypedClosure LedgerRules.Criterion LedgerRules.Criterion.UnseenMerges LedgerRules.Sort List
abbrev W256 := Fin (2 ^ 256)
abbrev GK := Fin 256 × Fin (aK + 1)
/-- a number is its 256-bit word; a point carries tag and arity -/
def codeK : Code W256 GK aK where
  c | .num k => Fin.ofNat _ k.toNat | _ => 0
  un w := .num w.val
  tg g n := (Fin.ofNat _ g, Fin.ofNat _ n)
  Tg g n := g < 256 ∧ n ≤ aK
  ty := ty
  un_cst _ := rfl
  c_un w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
  ti g n g' n' a b e := by
    have u := congrArg (·.1.val) e; have v := congrArg (·.2.val) e
    simp only [Fin.ofNat, Nat.mod_eq_of_lt a.1, Nat.mod_eq_of_lt b.1, Nat.mod_eq_of_lt (Nat.lt_succ_of_le a.2), Nat.mod_eq_of_lt (Nat.lt_succ_of_le b.2)] at u v
    exact ⟨u, v⟩
  le _ _ h := h.2
/-- numbers below 2^64 and the parameter word -/
def SmK (P : Par) (x : Term) : Prop := (∃ k : Nat, k < 2 ^ 64 ∧ x = .num k) ∨ x = .num (limbs P.branch P.pid P.win P.MAX)
variable {P : Par} {I : Term → Prop}
theorem sm_ex (z : Term) (n : Nat) : ∃ F : Finset Term, F.card ≤ n + 1 ∧ ∀ x, (∃ k : Nat, k < n ∧ x = .num k) ∨ x = z → x ∈ F :=
  ⟨insert z ((Finset.range n).image fun k : Nat => .num k), (Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_image_le.trans (Finset.card_range _).le)),
    fun x h => Finset.mem_insert.2 (h.symm.imp_right fun ⟨k, l, e⟩ => Finset.mem_image.2 ⟨k, Finset.mem_range.2 l, e.symm⟩)⟩
theorem smK_fin : {x | SmK P x}.Finite := let ⟨F, _, h⟩ := sm_ex _ (2 ^ 64); F.finite_toSet.subset h
theorem smK_cst (x) (h : SmK P x) : cst x = true := by rcases h with ⟨_, _, rfl⟩ | rfl <;> rfl
theorem smK_nm {x} (h : SmK P x) : TypedClosure.Nm symOps x := h.elim (fun ⟨k, l, e⟩ => ⟨k, by omega, e⟩) (· ▸ nm_pk ..)
theorem nm_wt {x} (h : TypedClosure.Nm symOps x) : codeK.Wt x := by
  obtain ⟨k, l, rfl⟩ := h; exact ⟨fun _ => congrArg (fun n : Nat => Term.num n) (Nat.mod_eq_of_lt l), nofun⟩
inductive QY (P : Par) (I : Term → Prop) : Term → Prop
  | base {x} : I x → QY P I x | seed p : QY P I (.seed p) | coin a b : QY P I (.coin a b) | sm {x} : SmK P x → QY P I x
  | h {t xs} : t < 256 → xs.length ≤ aK → (∀ j x, xs[j]? = some x → ty t xs.length j = true → TypedClosure.Nm symOps x) →
      (∀ j x, xs[j]? = some x → ty t xs.length j = false → QY P I x) → QY P I (.h t (.ofList xs))
theorem plc_get {o : Ops Term} {Q t n} : ∀ {xs j i x}, Plc o Q t n j xs → xs[i]? = some x → bif ty t n (j + i) then TypedClosure.Nm o x else Q x
  | _ :: _, _, 0, _, h, e => by cases e; exact h.1
  | _ :: r, j, i + 1, _, h, e => by rw [show j + (i + 1) = j + 1 + i by omega]; exact plc_get h.2 e
theorem qy_closed (lt) : TypedClosure.Closed (symOps lt) P (QY P I) := ⟨fun t xs a b h => .h a b (fun j x e k => by have := plc_get h e; rw [Nat.zero_add, k] at this; exact this)
  fun j x e k => by have := plc_get h e; rw [Nat.zero_add, k] at this; exact this, fun k l => .sm (.inl ⟨k, l, rfl⟩), .sm (.inr rfl)⟩
theorem QY.hash {g y} (q : QY P I (.h g y)) : I (.h g y) ∨ (y = .ofList y.args ∧ codeK.Tg g y.args.length) ∧ ∀ j x, y.args[j]? = some x →
    (ty g y.args.length j = true → TypedClosure.Nm symOps x) ∧ (ty g y.args.length j = false → QY P I x) := by
  cases q with
  | base i => exact .inl i
  | sm s => cases smK_cst _ s
  | h a b c d => rw [args_list]; exact .inr ⟨⟨rfl, a, b⟩, fun j x e => ⟨c j x e, d j x e⟩⟩
theorem QY.cst {y} (q : QY P I y) (k : cst y = true) : SmK P y ∨ I y := by
  cases q with | base i => exact .inr i | sm s => exact .inl s | _ => cases k
theorem qy_hon {T : Term → Prop} (h : ∀ x, T x → QY P I x) : (∀ y, Sub T y → codeK.Wt y ∨ Sub I y) ∧ ∀ y, codeK.Wp T y → cst y = true → SmK P y ∨ codeK.Wp I y := by
  have a : ∀ y, Sub T y → QY P I y ∨ TypedClosure.Nm symOps y ∨ Sub I y := fun y s => by
    induction s with
    | base t => exact .inl (h _ t)
    | arg _ m i =>
      rcases i with i | ⟨_, _, e⟩ | i
      · rcases i.hash with i | ⟨_, i⟩
        · exact .inr (.inr ((Sub.base i).arg m))
        · obtain ⟨j, e⟩ := getElem?_of_mem m
          exact (Bool.eq_false_or_eq_true _).elim (fun k => .inr (.inl ((i j _ e).1 k))) fun k => .inl ((i j _ e).2 k)
      · cases e
      · exact .inr (.inr (i.arg m))
  refine ⟨fun y s => (a y s).elim (fun q => ?_) (·.imp_left nm_wt), fun y w k => ?_⟩
  · refine or_iff_not_imp_right.2 fun n => ⟨fun k => (nm_wt (smK_nm ((q.cst k).resolve_right fun i => n (.base i)))).1 k, fun g x e => ?_⟩
    subst e; obtain ⟨u, v⟩ := q.hash.resolve_left fun i => n (.base i)
    exact ⟨u.1, u.2, fun j z e k => by obtain ⟨_, _, rfl⟩ := (v j z e).1 k; rfl⟩
  · rcases w with w | ⟨g, x, j, s, e, t⟩
    · exact ((h y w).cst k).imp_right .inl
    · rcases a _ s with q | ⟨_, _, z⟩ | i
      · exact q.hash.elim (fun i => .inr (.inr ⟨g, x, j, .base i, e, t⟩)) fun v => (((v.2 j y e).2 t).cst k).imp_right .inl
      · cases z
      · exact .inr (.inr ⟨g, x, j, i, e, t⟩)
theorem no_disk {c : Core Term} {E} : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → noDisk w.ev = true → ∀ m ∈ ms, ∀ p d, m ≠ .reveal (.disk p d)
  | [], _, _, _ => nofun
  | m :: ms, w, r, n => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, a, s⟩ := Option.bind_eq_some_iff.1 r; obtain ⟨e, _, p, _, t⟩ := TwoOrders.step_said s
    rw [p] at n; have n := Bool.and_eq_true_iff.1 n
    refine forall_mem_cons.2 ⟨fun q d z => ?_, no_disk ms a n.2⟩
    subst z; cases e <;> cases t; cases n.1
variable {A : Type} {D : Design} {accts roles mde B Rd lw} {s : Strat W256 A} {w}
theorem hon_of (du : ∀ lt I, StrictTotal lt → ∃ J, LedgerRules.PlanInvariant.Duty (D Term (symOps lt)) (symEnv accts roles lt) (QY P I) J) (nd : ∀ x, B x = true → noDisk x = true) :
    Exp.Hon codeK ⟨D, accts, roles, mde, B, Rd, lw, s, w, SmK P⟩ := ⟨fun _ h => nm_wt (smK_nm h), fun l n t p r => qy_hon fun x ⟨d, m, u⟩ => by
  obtain ⟨J, k⟩ := du p.lt _ p.ord
  exact (LedgerRules.PlanInvariant.clean_from k (fun _ => .seed _) LedgerRules.PlanInvariant.clean_start (fun m h => ⟨fun x u => .base ⟨_, mem_map_of_mem h, u⟩,
    no_disk p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (by simpa [noDisk, Play.x] using nd _ (Bool.and_eq_true_iff.1 r.2).2) m (mem_reverse.2 h)⟩) p.ok).view d m x u⟩
def InFamily (P : Par) (two : Bool) (R : Nat) (D : Design) : Prop := (∃ em, D = designV P two R em) ∨ D = designS P two R ∨ (∃ cap, D = PoolPartsShown.designPS P two R cap) ∨ ∃ em cap, D = node P (hGap P two R) em cap
/-- Exp.Hon for the recursive design: key indices below 2^64 and no stolen disk are all that is asked -/
theorem hon_K {two R} (d : Dials P two) (ac : ∀ a ∈ accts, a.2 < 2 ^ 64) (nd : ∀ x, B x = true → noDisk x = true)
    (e : InFamily P two R D) : Exp.Hon codeK ⟨D, accts, roles, mde, B, Rd, lw, s, w, SmK P⟩ :=
  hon_of (fun lt I o => by
    have S := hGap_sound (symOps lt) two d.ok R (Safe.ord_of o) (numInj_sym _) d.lag
    rcases e with ⟨_, rfl⟩ | rfl | ⟨cap, rfl⟩ | ⟨_, cap, rfl⟩
    · exact ⟨_, duty_V (qy_closed lt) d.vt d.ok S (fun _ _ => .coin ..) (fun _ _ => .coin ..) (fun _ => .coin ..) (fun _ => .seed _) ac⟩
    · exact ⟨_, duty_S (qy_closed lt) d.vt d.ok S (fun _ _ => .coin ..) (fun _ _ => .coin ..) (fun _ => .coin ..) (fun _ => .seed _) ac⟩
    · exact ⟨_, duty_P (qy_closed lt) d.vt d.ok S (fun _ _ => .coin ..) (fun _ _ => .coin ..) (fun _ => .coin ..) (fun _ => .seed _) ac cap⟩
    · exact ⟨_, duty_N (qy_closed lt) d.vt d.ok S (fun _ _ => .coin ..) (fun _ _ => .coin ..) (fun _ => .coin ..) (fun _ => .seed _) ac cap⟩) nd
/-- Byte from a count of the terms at or below the words seen: M no constants, N in all -/
theorem byte_K {two R n M N} (d : Dials P two) (ac : ∀ a ∈ accts, a.2 < 2 ^ 64) (nd : ∀ x, B x = true → noDisk x = true)
    (e : InFamily P two R D) (b : BAdv W256 A) (hb : ∀ o g ws, b o = .inl (g, ws) → g < 256 ∧ ws.length ≤ aK) :
    let X : Exp W256 A := ⟨D, accts, roles, mde, B, Rd, lw, codeK.strat b, w, SmK P⟩
    ({ X with Sm := fun _ => False } : Exp W256 A).Size codeK.c n M N → X.Byte codeK n M (N + (2 ^ 64 + 1)) := by
  intro X h; refine ⟨⟨b, rfl, hb⟩, hon_K d ac nd e, smK_fin, fun l k j le t p r F f => ?_⟩
  classical
  have o : ∀ x ∈ F, ¬ SmK P x → Sub (fun x => x ∈ t.vis ∨ False) x := fun x m n => by
    have : ∀ x, X.tch t x → Sub (fun x => x ∈ t.vis ∨ False) x ∨ SmK P x := fun x u => by
      induction u with
      | base p => exact p.imp_left fun p => .base (.inl p)
      | arg _ q i => exact .inl (i.elim (·.arg q) fun s => by cases smK_cst _ s)
    exact (this x (f x m)).resolve_right n
  refine ⟨?_, fun c => (h l k j le t p r F fun x m => o x m fun s => by have := c x m; rw [smK_cst _ s] at this; cases this).2 c⟩
  obtain ⟨S, s1, s2⟩ := sm_ex (.num (limbs P.branch P.pid P.win P.MAX)) (2 ^ 64)
  rw [← Finset.card_filter_add_card_filter_not (s := F) (SmK P), Nat.add_comm]
  exact Nat.add_le_add (h l k j le t p r _ fun x m => o x (Finset.mem_filter.1 m).1 (Finset.mem_filter.1 m).2).1
    ((Finset.card_le_card fun x m => s2 x ((Finset.mem_filter (p := SmK P)).1 m).2).trans s1)
end LedgerRules.Law
#print axioms LedgerRules.Law.hon_K
#print axioms LedgerRules.Law.byte_K
