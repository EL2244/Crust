-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepReply`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPrimed
import MoulinHelped.Adaptive.OnBytes.Proof.LinkActBase
open Shared.Gauss Moulin.Engine
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s s₀ : Wires G} {σ σ' : Mach G} {l : Link G} {x : Cut G} {c : ℕ} {common private' : Bytes}

theorem ok_if {β : Type} {c : Prop} [Decidable c] {p q : W G β} {Q} (h : c → Ok k g p s σ Q) (h' : ¬ c → Ok k g q s σ Q) :
    Ok k g (if c then p else q) s σ Q := by split_ifs with u; exacts [h u, h' u]
theorem ok_wide {β : Type} {f : Option ℕ → W G β} {Q} (i : Inv k g s σ) (h : Party G)
    (u : ∀ c σ', Still k g s σ σ' → (∀ l x bad, Checked σ l x bad → Checked σ' l x bad) → σ'.2.Unused c → (∀ o ∈ origins s, c ∉ o.seeds) →
      (sh σ').namesOf[c]? = some (some h) → Ok k g (f (some c)) s σ' Q) :
    Ok k g (down (.sec (.source h)) >>= fun _ => (some <$> down (.sec .seed)) >>= f) s σ Q := by
  refine ok_then (ok_source i h) ?_
  rintro _ s σ₁ - ⟨rfl, r₁, e₁, -⟩
  refine ok_bind (ok_map (ok_mono (Act.ok_and (Act.ok_seed r₁.inv) (ok_down (Q := fun y _ σ' => Does k g (.sec .seed) σ₁ y σ') fun _ _ d _ => d)) ?_))
  rintro c s σ₂ - ⟨⟨rfl, r₂, -⟩, ⟨-, ⟨a1, a2⟩, -⟩, a4⟩
  have F := r₁.inv.1
  have a1 : c = (sh σ₁).names.length := a1
  have a2 : sh σ₂ = { sh σ₁ with names := (sh σ₁).names ++ [.inl (sh σ₁).names.length], namesOf := (sh σ₁).namesOf ++ [(sh σ₁).owner] } := a2
  have old (o) (m : o ∈ origins s) : c ∉ o.seeds := fun v => (F.names.2 c ((F.made o m).1.seeds.2.1 v)).ne a1
  refine u c σ₂ (r₁.trans r₂) (fun l x bad v => ?_) ⟨?_, fun v => ?_, fun y m => ?_, fun y m v => ?_⟩ old ?_
  · unfold Checked pairOf at v ⊢; rw [a2, e₁]; exact v
  · rw [a4]; exact List.mem_cons_self
  · rw [a4] at v; exact (F.fell.out c v).1.ne a1
  · obtain ⟨-, -, ⟨r, -, d⟩, -⟩ := F.firsts.1 y (r₂.firsts ▸ m); exact old (stat y.2.2) d.origin
  · exact (F.names.2 _ (F.fell.wides y (r₂.wides ▸ m)).1).ne (v.symm.trans a1)
  · rw [a2, a1, ← F.fell.lens.2.2, e₁]; exact get_last ..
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
theorem ok_owing (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) {r} (u : l.n = 19 → l.attempts = 0 → Snap σ l ∧ l.sid.length = 64 ∧ l.party ∉ fl σ ∧
    l.fallen = fl σ ∧ (∀ l' ∈ σ.2.seals, l'.first ≠ l.first) ∧ l.task.slots = 0) : Ok k g (l.owing r) s σ
    fun l' s' σ' => s' = s ∧ Still₀ k g s σ σ' ∧ sh σ' = sh σ ∧ (l.n ≠ 19 → σ'.1 = σ.1) ∧ (l.n ≠ 19 → l.fast = false → σ' = σ) ∧
      ∃ y o e, l' = { l with ctx := y, owed := o, extra := e } := by
  unfold Link.owing
  split_ifs with a b b'
  · refine ok_then (ok_hash _ _ i) ?_
    rintro y s' σ₁ x ⟨rfl, r₁, e₁, hd, -⟩
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := u a.1 a.2.1
    have so : SealOk σ₁ { l with ctx := y } := ⟨u2, ⟨_, by rw [Byte.pack_length]; decide, hd⟩, u1.mono r₁.grows, u6⟩
    rw [map_eq_pure_bind]
    refine ok_then (ok_owed r₁.inv (fa.sealsCalm G k g _ σ₁ ok r₁.inv.1 x _ (u1.mono r₁.grows) so a.2.2 (r₁.fl ▸ u3) (r₁.fl ▸ u4) (r₁.seals ▸ u5)) so
      (let ⟨y, m, e, _⟩ := u1.mono r₁.grows; ⟨y, m, e⟩)) ?_
    rintro o s' σ₂ - ⟨rfl, r₂, e₂⟩
    exact ok_pure fun _ => ⟨rfl, r₁.toStill₀.trans r₂, (congrArg (·.2.1) e₂).trans e₁, fun n => (n a.1).elim, fun n => (n a.1).elim, _, _, _, rfl⟩
  · exact ok_pure fun _ => ⟨rfl, (Still.refl i).toStill₀, rfl, fun _ => rfl, fun _ _ => rfl, _, _, _, rfl⟩
  · rw [map_eq_pure_bind]
    refine ok_then (ok_idle i trivial) ?_
    rintro y s' σ' - ⟨rfl, r, e, -⟩
    exact ok_pure fun _ => ⟨rfl, r.toStill₀, congrArg (·.2.1) e, fun _ => e, fun _ f => absurd b.1 (by simp [f]), _, _, _, rfl⟩
  · exact ok_pure fun _ => ⟨rfl, (Still.refl i).toStill₀, rfl, fun _ => rfl, fun _ _ => rfl, _, _, _, rfl⟩
theorem ok_after (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) {L : Link G} {r bad} (tk : ℕ → ℕ)
    (u : L.n = 19 → L.attempts = 0 → Snap σ L ∧ L.sid.length = 64 ∧ L.party ∉ fl σ ∧ L.fallen = fl σ ∧ (∀ l' ∈ σ.2.seals, l'.first ≠ L.first) ∧
      L.task.slots = 0)
    (P : ∀ σ', Still₀ k g s σ σ' → sh σ' = sh σ → (L.n ≠ 19 → σ'.1 = σ.1) → (L.n ≠ 19 → L.fast = false → σ' = σ) →
      Primed k g s (plus σ' L r) c l L r ⟨fun _ => none, L.received x, bad⟩) : Ok k g (do
    let l ← L.owing r
    let before ← down .look
    let said := l.deposits (← down (.step l r ⟨fun _ => none, l.received x, bad⟩))
    let now ← down .look
    modify fun s => { s with rounds := if l.fast ∧ l.runBelow.isRight ∧ l.party ∈ l.task.signers ∧ said matches .sent _ then l :: s.rounds else s.rounds }
    let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
    if before.2.length < now.2.length then
      modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
    let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
    let picks := pickBytes (at'.getRight?.bind (now.1[·]?))
    let l := if before.1.length < now.1.length ∧ L.task.slots ≠ 0 then { l with task := L.task.afterCommit, n := 17 } else l
    Link.put { l with runBelow := at', live := live, taken := tk live, picks := picks } c said) s σ fun _ => Inv k g := by
  refine ok_then (ok_owing fa ok i u) ?_
  rintro l' s σ' - ⟨rfl, r', e, e', e'', cx, ow, ex, rfl⟩
  exact ok_tail ((P σ' r' e e' e'').owned cx ow ex) fa ok tk
theorem keygen_pass (ρ : ℕ) : passAt (Task.keygen ρ : Task G) = 23 := rfl
theorem ok_reply (fa : Facts) (ok : k.Ok) (i : Inv k g s₀ σ) (m : s₀.links[c]? = some l)
    (once : l.attempts = 0 → l.n = 18 → ∀ l' ∈ σ.2.seals, l'.first ≠ l.first) :
    Ok k g (l.reply k c common private') s₀ σ fun _ => Inv k g := by
  have M := (i.2 l (List.mem_of_getElem? m)).here i.1 (List.mem_of_getElem? m)
  have hw : l.n + 1 = 23 ∧ (l.task matches .keygen _) → l.fast = false := fun u => by
    have R := (i.2 l (List.mem_of_getElem? m)).2
    rcases e : l.runBelow with e' | e' <;> rw [e] at R
    · exact R.2.1.1.2
    · obtain ⟨a, -, -, -, -, -, ⟨ps, -⟩, -⟩ := R
      obtain ⟨ρ, hρ⟩ : ∃ ρ, l.task = .keygen ρ := by rcases h : l.task with ρ | _ | _ <;> simp_all
      rw [hρ, keygen_pass] at ps; omega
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
  refine ok_t2 i₁ (cut_parts cut).1 (List.mem_append.2 ((mem_union.1 M.2).imp mem_olds.2 mem_news.2))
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
  have tail (w σ₆) (r₆ : Still k g s σ₅ σ₆) (e₆ : l.n = 0 → σ₆ = σ₅) (c₆ : ∀ l x bad, Checked σ₅ l x bad → Checked σ₆ l x bad)
      (kw : if l.n + 1 = 23 ∧ l.task matches .keygen _ then ∃ c, w = some c ∧ σ₆.2.Unused c ∧ (∀ o ∈ origins s, c ∉ o.seeds) ∧
        (sh σ₆).namesOf[c]? = some (some (k.host l.party)) else w = l.wide) :=
    ok_after (x := x) (c := c) (l := l) (bad := bad) (L := worded (taken l rid dg keys runs apart) x ((taken l rid dg keys runs apart).common x s₀
        (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) common) w fm s₀.fallen)
      (r := marked fm ((taken l rid dg keys runs apart).common x s₀
        (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) common)) fa ok r₆.inv
      (fun live => (fit G.point l.task.parties l.task.f ((taken l rid dg keys runs apart).common x s₀
        (if l.n + 1 = 3 ∧ l.task.attempts ≠ 0 then audits g (encode [rid, x.word]) else 0) common).list).elim 0
          fun y => (List.range live).countP fun n => (y 0 n).1 = 1)
      (fun n t0 => by
        have n18 : l.n = 18 := Nat.succ.inj n
        have n0 : l.n ≠ 0 := by omega
        obtain ⟨-, rfl, rfl, rfl⟩ := k1 n0; rw [if_neg n0] at hr; subst hr
        have R₀ := i.2 l (List.mem_of_getElem? m); have R := R₀.2
        have : l.task.slots = 0 ∧ Snap σ l ∧ ∃ d, Digests g s₀ σ l d := by
          rcases e : l.runBelow with e' | e' <;> rw [e] at R
          · obtain ⟨a, -, -, ps, -, b, -⟩ := R.2.2 o
            exact ⟨not_not.1 fun v => by rw [passAt_packed v] at ps; omega, (b (by omega)).1, _, (b (by omega)).2⟩
          · obtain ⟨a, -, -, b, c, -, ps, -⟩ := R; exact ⟨ps.2, b, _, c⟩
        obtain ⟨k0', sn, d, -, -, nb, ch⟩ := this
        have U := up.trans r₆
        exact ⟨sn.mono U.grows, rid_length i.1 ch, U.fl ▸ (R₀.1 o).2.2, i.1.fell.wire.trans U.fl.symm, U.seals ▸ once t0 n18, k0'⟩)
      fun σ₇ r₇ e₇ e₇' e₇'' => by
        rw [plus_marked]
        refine primed_of ok B ((up.trans r₆).toStill₀.trans r₇) hm t2 (fun n => ?_) ?_
          (hd.mono (((r₄.trans r₅).trans r₆).grows.trans r₇.grows)) (fun n => (k1 n).2) (fun n => ?_) ?_
        · have := c₆ l x bad (by unfold Checked at ck ⊢; rw [e₅', (k1 n).1, e₃']; exact ck)
          unfold Checked at this ⊢; rw [e₇]; exact this
        · split_ifs at hr ⊢; exacts [hr.mono ((((r₃.trans r₄).trans r₅).trans r₆).grows.trans r₇.grows), hr]
        · have := k0 n
          have z₇ : σ₇.1 = σ₄.1 := (e₇' (show l.n + 1 ≠ 19 by omega)).trans ((congrArg Prod.fst (e₆ n)).trans e₅)
          rcases σ₇ with ⟨z, μ⟩; obtain rfl : z = σ₄.1 := z₇; exact this
        · by_cases hu : l.n + 1 = 23 ∧ l.task matches .keygen _
          · rw [e₇'' (show l.n + 1 ≠ 19 by omega) (hw hu)]; exact kw
          · exact (if_neg hu).mpr ((if_neg hu).mp kw)
  refine ok_if (fun u => ?_) fun u => ?_
  · replace u : l.n + 1 = 23 ∧ l.task matches .keygen _ := u
    exact ok_wide r₅.inv _ fun c σ₆ r₆ c₆ a1 a2 a3 => tail _ σ₆ r₆ (fun n => by omega) c₆ ((if_pos u).mpr ⟨c, rfl, a1, a2, a3⟩)
  · exact tail _ σ₅ (.refl r₅.inv) (fun _ => rfl) (fun _ _ _ v => v) ((if_neg u).mpr rfl)
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
