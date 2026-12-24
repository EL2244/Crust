import MoulinHelped.Proof.LinkKeepPrimed
open Shared.Gauss Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {k : Kit G} {g : Fix'} {s s₀ : Wires G} {σ σ' : Mach G} {l : Link G} {x : Cut G} {c : ℕ} {common private' : Bytes}

theorem facts_short (d : Vals) (ts : Bytes) (w : Vals) (y : Step) : (factsOf d ts w y).length ≤ 2 ^ 18 := by
  cases y <;> try exact Nat.zero_le _
  rename_i y
  have one (τ : ℕ) : ((y τ).elim [] fun c => le 1 τ ++ (List.ofFn fun e => (.ofNat 256 (c e % 3).toNat : Fin 256)) ++
      pack [(false, 128)] (ofP fun n => (nth (times c (conj c)) n : ℤ)) ++
      pack [(true, 1536)] (skip (0, 1536 * (ts.map (·.val)).idxOf τ) w)).length ≤ 6000 := by
    cases y τ
    · exact Nat.zero_le _
    · simp only [Option.elim, List.length_append, List.length_ofFn, Byte.pack_length _ _, Byte.le_length]; decide
  have := List.sum_le_card_nsmul _ 6000 (fun n m => by obtain ⟨τ, -, rfl⟩ := List.mem_map.1 m; exact one τ :
    ∀ n ∈ (List.range 32).map fun τ => ((y τ).elim [] fun c => le 1 τ ++ (List.ofFn fun e => (.ofNat 256 (c e % 3).toNat : Fin 256)) ++
      pack [(false, 128)] (ofP fun n => (nth (times c (conj c)) n : ℤ)) ++
      pack [(true, 1536)] (skip (0, 1536 * (ts.map (·.val)).idxOf τ) w)).length, n ≤ 6000)
  simp only [factsOf, List.length_append, List.length_flatMap, Byte.pack_length _ _]
  simp only [List.length_map, List.length_range, smul_eq_mul] at this
  simp only [Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, if_false]
  omega
theorem cells_short (t : Task G) {p : Bytes} (c : Bytes) (h : p.length ≤ 8192) : (cellsOf t p c).length ≤ 2 ^ 16 := by
  have : (cellsOf t p c).length = 120 * (p.length / 256) := by simp [cellsOf, List.length_flatMap, Function.comp_def, mul_comm]
  rw [this]; omega
theorem later_short (l : Link G) (w : Vals) (c : Bytes) (h : l.picks.length ≤ 8192) : (l.later w c).length ≤ 2 ^ 18 := by
  have := cells_short l.task c h
  unfold Link.later
  split_ifs <;> simp only [List.length_append, Byte.pack_length _ _, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Bool.false_eq_true, if_false, if_true] <;> omega
theorem rid_length (F : Firm k g s σ) {t p nb rid y n tr st past} (c : Chain g s σ t p nb rid y n tr st past) : rid.length = 64 := by
  induction c with
  | base _ b => exact (congrArg List.length (F.hashes _ b)).trans List.length_ofFn
  | view _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | wave _ _ _ _ _ _ _ _ _ ih => exact ih
  | pass _ _ _ ih => exact ih
theorem ok_facts (i : Inv k g s σ) (b : l.picks.length ≤ 8192) : Ok k g (l.facts x s₀ common) s σ
    fun m s' σ' => s' = s ∧ Still k g s σ σ' ∧ σ'.1 = σ.1 ∧ Marks l m := by
  unfold Link.facts
  split_ifs with u v
  · rw [map_eq_pure_bind]
    refine ok_then (ok_idle i trivial) ?_
    rintro y s' σ' - ⟨rfl, r, e, -⟩
    exact ok_pure fun _ => ⟨rfl, r, e, by rintro _ ⟨⟩; exact ⟨u.1, u.2, facts_short ..⟩⟩
  · exact ok_pure fun _ => ⟨rfl, .refl i, rfl, by rintro _ ⟨⟩; exact ⟨u.1, u.2, later_short _ _ _ b⟩⟩
  · exact ok_pure fun _ => ⟨rfl, .refl i, rfl, nofun⟩
theorem ok_owing (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) {r} (u : l.n = 19 → Snap σ l ∧ l.sid.length = 64) : Ok k g (l.owing r) s σ
    fun l' s' σ' => s' = s ∧ Still k g s σ σ' ∧ sh σ' = sh σ ∧ (l.n ≠ 19 → σ'.1 = σ.1) ∧
      ∃ y o e, l' = { l with ctx := y, owed := o, extra := e } := by
  unfold Link.owing
  split_ifs with a b b'
  · refine ok_then (ok_hash _ _ i) ?_
    rintro y s' σ₁ x ⟨rfl, r₁, e₁, hd, -⟩
    have so : SealOk σ₁ { l with ctx := y } := ⟨(u a.1).2, _, by rw [Byte.pack_length]; decide, hd⟩
    rw [map_eq_pure_bind]
    refine ok_then (ok_owed r₁.inv (fa.sealsCalm G k g _ σ₁ ok r₁.inv.1 x _ ((u a.1).1.mono r₁.grows) so a.2.2) so) ?_
    rintro o s' σ₂ - ⟨rfl, r₂, e₂⟩
    exact ok_pure fun _ => ⟨rfl, r₁.trans r₂, (congrArg (·.2.1) e₂).trans e₁, fun n => (n a.1).elim, _, _, _, rfl⟩
  · exact ok_pure fun _ => ⟨rfl, .refl i, rfl, fun _ => rfl, _, _, _, rfl⟩
  · rw [map_eq_pure_bind]
    refine ok_then (ok_idle i trivial) ?_
    rintro y s' σ' - ⟨rfl, r, e, -⟩
    exact ok_pure fun _ => ⟨rfl, r, congrArg (·.2.1) e, fun _ => e, _, _, _, rfl⟩
  · exact ok_pure fun _ => ⟨rfl, .refl i, rfl, fun _ => rfl, _, _, _, rfl⟩
theorem ok_reply (fa : Facts) (ok : k.Ok) (i : Inv k g s₀ σ) (m : s₀.links[c]? = some l) :
    Ok k g (l.reply k c common private') s₀ σ fun _ => Inv k g := by
  have M := (i.2 l (List.mem_of_getElem? m)).here i.1 (List.mem_of_getElem? m)
  unfold Link.reply
  refine ok_get (ok_need i fun o => ok_modify ?_)
  have i₁ := inv_close i m
  split
  swap; · exact ok_fail fun _ => i₁
  rename_i x cut
  have B : Reading k g s₀ { s₀ with links := s₀.links.set c { l with isOpen := false } } σ c l x common private' :=
    ⟨i, m, o, grows_set (new := []) m rfl fun _ => rfl, i₁, (origins_set (L := { l with isOpen := false }) (new := s₀.stored) m rfl).symm,
      List.getElem?_set_self (List.getElem?_eq_some_iff.1 m).1, cut⟩
  generalize ({ s₀ with links := s₀.links.set c { l with isOpen := false } } : Wires G) = s at i₁ B ⊢
  refine ok_t2 i₁ (cut_parts cut).1 (List.mem_append.2 ((mem_union.1 (mem_sdiff.1 M.2).1).imp mem_olds.2 mem_news.2))
    fun t2 => ok_then (ok_spoiled i₁) ?_
  rintro bad s σ₁ - ⟨rfl, r₁, e₁, ck⟩
  refine ok_ite (P := fun rid s' σ' => s' = s ∧ Still k g s σ₁ σ' ∧ sh σ' = sh σ₁ ∧
    if l.n = 0 then Hashed σ' "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) rid else rid = l.sid) ?_ ?_
  · split_ifs
    exacts [ok_mono (ok_hash _ _ r₁.inv) fun _ _ _ _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩, ok_pure fun _ => ⟨rfl, .refl r₁.inv, rfl, rfl⟩]
  rintro rid s σ₀ - ⟨rfl, r₀, e₀, hr⟩
  refine ok_then (ok_facts r₀.inv (i.1.brief l (List.mem_of_getElem? m))) ?_
  rintro fm s σ₂ - ⟨rfl, rf, ef, hm⟩
  have r₂ := r₀.trans rf
  have e₂ : sh σ₂ = sh σ₁ := (congrArg (·.2.1) ef).trans e₀
  replace hr : if l.n = 0 then Hashed σ₂ "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) rid else rid = l.sid := by
    split_ifs at hr ⊢; exacts [hr.mono rf.grows, hr]
  refine ok_then (ok_hash _ _ r₂.inv) ?_
  rintro dg s σ₃ - ⟨rfl, r₃, e₃, hd, -⟩
  have e₃' : sh σ₃ = sh σ := e₃.trans (e₂.trans (congrArg (·.2.1) e₁))
  have r₃' := (r₁.trans r₂).trans r₃
  refine ok_ite (ok_keys fa ok B r₃' e₃') ?_
  rintro l₂ s σ₄ - ⟨rfl, r₄, el, k1, k0⟩
  obtain ⟨keys, runs, apart, rfl⟩ : ∃ keys runs apart, l₂ = taken l rid dg keys runs apart := ⟨_, _, _, el⟩
  refine ok_ite (P := fun a s' σ' => s' = s ∧ Still k g s σ₄ σ' ∧ σ'.1 = σ₄.1 ∧
    a = if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) ?_ ?_
  · by_cases u : l.n + 1 = 3 ∧ l.task.attempts ≠ 0
    · rw [if_pos u, if_pos (show (taken l rid dg keys runs apart).n = 3 ∧ _ from u)]
      exact ok_mono (ok_idle r₄.inv trivial) fun _ _ _ _ u => ⟨u.1, u.2.1, u.2.2.1, eq_of_heq (u.2.2.2.2.1.2 _ rfl)⟩
    · rw [if_neg u, if_neg (show ¬ ((taken l rid dg keys runs apart).n = 3 ∧ _) from u)]
      exact ok_pure fun _ => ⟨rfl, .refl r₄.inv, rfl, rfl⟩
  rintro a s σ₅ - ⟨rfl, r₅, e₅, rfl⟩
  have e₅' : sh σ₅ = sh σ₄ := congrArg (·.2.1) e₅
  have up := (r₃'.trans r₄).trans r₅
  refine ok_then (ok_owing fa ok r₅.inv fun n => ?_) ?_
  · have n18 : l.n = 18 := Nat.succ.inj n
    have n0 : l.n ≠ 0 := by omega
    obtain ⟨-, rfl, rfl, rfl⟩ := k1 n0; rw [if_neg n0] at hr; subst hr
    have R := (i.2 l (List.mem_of_getElem? m)).2
    have : Snap σ l ∧ ∃ d, Digests g s₀ σ l d := by
      rcases e : l.runBelow with e' | e' <;> rw [e] at R
      · obtain ⟨a, -, -, -, -, b, -⟩ := R.2.2 o; exact ⟨(b (by omega)).1, _, (b (by omega)).2⟩
      · obtain ⟨a, -, -, b, c, -⟩ := R; exact ⟨b, _, c⟩
    obtain ⟨sn, d, -, -, nb, ch⟩ := this
    exact ⟨sn.mono up.grows, rid_length i.1 ch⟩
  rintro l₆ s σ₆ - ⟨rfl, r₆, e₆, e₆', cx, ow, ex, rfl⟩
  have P := (primed_of ok B (up.trans r₆) hm t2 ck
    (by split_ifs at hr ⊢; exacts [hr.mono (((r₃.trans r₄).trans r₅).trans r₆).grows, hr]) (hd.mono ((r₄.trans r₅).trans r₆).grows)
    (fun n => ⟨e₆.trans (e₅'.trans ((k1 n).1.trans e₃')), (k1 n).2⟩) fun n => ⟨(k0 n).1, fun r h => by
      have := (k0 n).2 r h; unfold Keys KeyedBy Belongs Ctx Hashed sh lg at this ⊢
      rw [e₆' (show l.n + 1 ≠ 19 by omega), e₅]; exact this⟩).owned cx ow ex
  rw [← plus_marked (m := fm)] at P
  exact ok_tail P fa ok fun live => (fit G.point l.task.parties l.task.f ((taken l rid dg keys runs apart).common x s₀
    (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) common).list).elim 0
      fun y => (List.range live).countP fun n => (y 0 n).1 = 1
end MoulinHelped.Linking.Keep
