import Ml87.Glaze.Joined.Proof.Session.StepsLoop
import Ml87.Glaze.Joined.Proof.Session.StepsTie
import Ml87.Glaze.Joined.Proof.Session.SaneLight
-- A copy of `Glaze.Joined.Proof.Session.SaneProve` at the constants of ML-DSA-87.
/-! # Sessions: the step Prove keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {K : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {s : Sim Γ} {c : Core U Z} {id : Sid} {p : Pool Γ}
  {i : Party Γ.ρ} {run b n : ℕ} {h : Held Γ} {v : View} {kept : Block Γ (Option (Dig × Chal))} {o : Block Γ Score} {x : Dig × Chal}
  {sum : Pad 11} {path : List Dig} {seeds : Party Γ.ρ → B32} {os : Party Γ.ρ → Score} {R : NowSt U Z} {α β : Type}

/-! ## Programs that read the typed oracles -/
theorem Keeps.trans {T T' T'' : Table Γ} (k : Keeps T T') (k' : Keeps T' T'') : Keeps T T'' := fun z w h => k' z w (k z w h)
/-- The program calls typed oracles alone, and the table at its end shows `P`. -/
def Fills (P : α → Table Γ → Prop) : Code Γ α → Table Γ → Prop
  | .ret a, T => P a T
  | .draw _ f, T => ∀ y, Fills P (f y) T
  | .ask y f, T => ∃ z, ∃ e : y = .ora z, ∀ w T', Keeps T T' → T' z = some w → Fills P (f (cast (congrArg Op.Ans e).symm w)) T'
theorem mem_now_ora {z : Ora Γ} {r} (hr : r ∈ (nowOp U Z j g N d a K i (.ora z) R).support) :
    Keeps R.1.1.table r.2.1.1.table ∧ r.2.1.1.table z = some r.1 := by
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  rcases (mem_ora hw).2 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e']
  · exact ⟨.refl _, e⟩
  · exact ⟨table_keeps _ e, update_self ..⟩
theorem set_run (q : Code Γ α) (e : R.1.2.Set) : ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) q R).support, r.2.1.2.Set :=
  lawWith_inv (h := nowOp U Z j g N d a K i) (Inv := fun R => R.1.2.Set) (fun x _ => marks_stay (y := .act i x)) q e
namespace Fills
variable {P : α → Table Γ → Prop} {Q : β → Table Γ → Prop} {q : Code Γ α} {T : Table Γ}
theorem bind {f : α → Code Γ β} (h : Fills P q T) (hf : ∀ y T', Keeps T T' → P y T' → Fills Q (f y) T') : Fills Q (q >>= f) T := by
  induction q generalizing T with
  | ret a => exact hf a T (.refl T) h
  | draw l f ih => exact fun y => ih y (h y) hf
  | ask y f ih =>
    obtain ⟨z, rfl, h⟩ := h
    exact ⟨z, rfl, fun w T' k e => ih w (h w T' k e) fun y T'' k' => hf y T'' (k.trans k')⟩
theorem ora (z : Ora Γ) (T : Table Γ) : Fills (fun w T' => T' z = some w) (op (.ora z)) T := ⟨z, rfl, fun _ _ _ e => e⟩
theorem each {m : ℕ} {f : Fin m → Code Γ α} {P : Fin m → α → Table Γ → Prop} (mono : ∀ l y T T', Keeps T T' → P l y T → P l y T')
    (h : ∀ l T, Fills (P l) (f l) T) (T : Table Γ) : Fills (fun y T => ∀ l, P l (y l) T) (Common.each m f) T := by
  induction m generalizing T with
  | zero => exact fun l => l.elim0
  | succ m ih =>
    exact (h 0 T).bind fun y T₁ _ h₁ => (ih (fun l => mono l.succ) (fun l => h l.succ) T₁).bind fun w T₂ k h₂ l =>
      Fin.cases (mono _ _ _ _ k h₁) (fun l => h₂ l) l
theorem members {S : Finset (Party Γ.ρ)} {y₀ : α} {f : Party Γ.ρ → Code Γ α} {P : Party Γ.ρ → α → Table Γ → Prop}
    (mono : ∀ l y T T', Keeps T T' → P l y T → P l y T') (h : ∀ l T, Fills (P l) (f l) T) (T : Table Γ) :
    Fills (fun y T => ∀ l, l ∈ S → P l (y l) T) (forMembers S y₀ f) T := by
  refine each (P := fun l y T => l ∈ S → P l y T) (fun l y T T' k h e => mono l y T T' k (h e)) (fun l T => ?_) T
  split_ifs with c
  · simpa only [c, forall_const] using h l T
  · exact fun e => absurd e c
theorem climb (m r : ℕ) (y : Dig) (path : List Dig) (T : Table Γ) :
    Fills (fun w T => ∀ root, w = some root → Way T m r root y) (HashTree.climb (fun l r => op (.ora (.sumTree l r))) m r y path) T := by
  induction m generalizing r path T with
  | zero =>
    intro root e
    split_ifs at e
    exact (Option.some.inj e).symm
  | succ m ih =>
    rcases path with _ | ⟨y', path⟩
    · exact nofun
    refine (ih _ path T).bind fun w T' _ hw => ?_
    rcases w with _ | z
    · exact nofun
    have hw := hw z rfl
    rw [Option.elim_some]
    split_ifs at hw ⊢ with c
    · exact ⟨_, rfl, fun w T'' k e root er => ⟨z, y', Option.some.inj er ▸ e, by rw [if_pos c]; exact hw.mono k⟩⟩
    · exact ⟨_, rfl, fun w T'' k e root er => ⟨y', z, Option.some.inj er ▸ e, by rw [if_neg c]; exact hw.mono k⟩⟩
/-- After the program a mark is set, or the state is sane and its table shows `P`. -/
theorem sane (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (h : Fills P q R.1.1.table) (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) :
    ∀ r ∈ (lawWith (nowOp U Z j g N d a K i) q R).support,
      r.2.1.2.Set ∨ Sane U Z j g N (keyOf d a).pub t r.2.1.1 r.2.2.1.1 ∧ P r.1 r.2.1.1.table := by
  induction q generalizing R with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .inr ⟨H, h⟩
  | draw l f ih => intro r hr; obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y (h y) H r hy
  | ask y f ih =>
    obtain ⟨z, rfl, h⟩ := h
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (H.fine_ora hT (.inr ⟨i, rfl⟩) y hy).elim (fun e => .inl (set_run _ e r hr))
      fun H' => ih y.1 (h _ _ (mem_now_ora hy).1 (mem_now_ora hy).2) H' r hr
end Fills

/-! ## The reads of Prove -/
variable (id h b n sum path seeds) in
def proveReads : Code Γ (Option Dig × (Party Γ.ρ → Pad 11)) := do
  let e ← rebound id h b n sum path seeds
  let pads ← forMembers h.set 0 fun l => op (.ora (.cellPad id l b (seeds l) n))
  pure (e, pads)
variable (id h b n sum seeds) in
/-- What the table holds after them. -/
def Rebuilt (r : Option Dig × (Party Γ.ρ → Pad 11)) (T : Table Γ) : Prop := (∀ e, r.1 = some e → ∃ cms root,
  Lists T e cms root ∧ Opens T id b h.set cms seeds ∧ Summed T id h.order b root n sum) ∧ Pads T id b h.set seeds n r.2
theorem fills_reads (T : Table Γ) : Fills (Rebuilt id b n h sum seeds) (proveReads id b n h sum path seeds) T := by
  refine Fills.bind (P := fun r T => ∀ e, r = some e → ∃ cms root, Lists T e cms root ∧ Opens T id b h.set cms seeds ∧ Summed T id h.order b root n sum) ?_
    fun e T₁ _ h₁ => (Fills.members (P := fun l y T => T (.cellPad id l b (seeds l) n) = some y) (fun _ _ _ _ k => k _ _)
      (fun _ => Fills.ora _) T₁).bind fun pads T₂ k h₂ => ⟨fun e er => let ⟨cms, root, a1, a2, a3⟩ := h₁ e er; ⟨cms, root, a1.mono k, a2.mono k, a3.mono k⟩, h₂⟩
  refine (Fills.members (P := fun l y T => T (.padCommit id l b (seeds l)) = some y) (fun _ _ _ _ k => k _ _) (fun _ => Fills.ora _) T).bind
    fun cms T₁ _ h₁ => (Fills.ora _ T₁).bind fun list T₂ k₂ h₂ => (Fills.ora _ T₂).bind fun leaf T₃ k₃ h₃ =>
      (Fills.climb _ _ _ _ T₃).bind fun root T₄ k₄ h₄ => ?_
  rcases root with _ | root
  · exact nofun
  refine ⟨_, rfl, fun e T₅ k₅ h₅ e' er => ⟨onSet h.set cms, root, ⟨list, Option.some.inj er ▸ h₅, k₅ _ _ (k₄ _ _ (k₃ _ _ h₂))⟩, fun l hl => ?_,
    leaf, (h₄ root rfl).mono k₅, k₅ _ _ (k₄ _ _ h₃)⟩⟩
  rw [onSet, if_pos hl]
  exact ⟨nofun, k₅ _ _ (k₄ _ _ (k₃ _ _ (k₂ _ _ (h₁ l hl))))⟩
variable (i n h v o seeds os) in
/-- The tests of Prove. -/
def Tested (e : Option Dig) (pick : Option Dig) (x : Dig × Chal) : Prop :=
  e = some v.e ∧ seeds i = v.seed ∧ os i = o n ∧ h.order.line.InWindow (∑ l ∈ h.set, os l) ∧ pick = some x.1
variable (id i b n h v kept o seeds os) in
/-- What follows the reads and the steering. -/
def proveEnd (l : Ledger Γ) (e : Option Dig) (pick : Option Dig) : Code Γ (Said Γ × Ledger Γ) :=
  (kept n).elim (pure (.refused, l.staged id h b .used)) fun x => if Tested i n h v o seeds os e pick x then
    (·.elim (.refused, l.staged id h b .used) fun ℓ => (.proved ℓ, l.staged id h b (.proved v.ct n x os ℓ))) <$> op (.prove id (h.order.number b n) v.ct x (o n))
  else pure (.refused, l.staged id h b .used)
theorem control_prove {l : Ledger Γ} (hh : l.pools id = some h) (st : h.stage b = .scored v kept o) (hn : n < h.order.K) :
    control k i run (.inr (.prove id b n sum path seeds os)) l = proveReads id b n h sum path seeds >>= fun r =>
      steer h.order.rules k v.mu (sum - ∑ l ∈ h.set, r.2 l) >>= proveEnd id i b n h v kept o seeds os l r.1 := by
  simp only [control, hh, st, if_pos hn, proveReads, bind_assoc, pure_bind]
  unfold proveEnd
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => if_congr Iff.rfl rfl rfl))))
theorem control_prove_no {l : Ledger Γ} (no : ∀ h v kept o, l.pools id = some h → h.stage b = .scored v kept o → ¬ n < h.order.K) :
    control k i run (.inr (.prove id b n sum path seeds os)) l = pure (.refused, l) := by
  simp only [control]
  split
  · split
    · exact if_neg (no _ _ _ _ ‹_› ‹_›)
    · rfl
  · rfl

/-! ## The proof -/
/-- What is known of a block that was scored. -/
theorem Sane.scoredAt (H : Sane U Z j g N k t s c) (hh : (t.2 i).pools id = some h) (st : h.stage b = .scored v kept o) :
    ∃ q, s.pools id = some q ∧ h.set = q.set ∧ h.order = q.order ∧ Viewed g k s id q b i v ∧ s.view (id, b, i) ≠ none ∧
      ∀ m < q.order.K, ∀ x, kept m = some x → Sent s c id q.order (q.order.number b m) i x.2 (o m) ∧ x.2 = ballOf g x.1 := by
  obtain ⟨-, q, hq, a0, a1, -, a2⟩ := H.ledgers i id h hh
  have a2 := (a2 b).1
  rw [st] at a2
  exact ⟨q, hq, a0, a1, a2.1, a2.1.1.1.trans_ne (Option.some_ne_none _), fun m hm x e => by simpa only [e, Option.elim_some] using a2.2.1 m hm⟩
theorem Sane.pickedAt (H : Sane U Z j g N k t s c) (hh : (t.2 i).pools id = some h) (st : h.stage b = .scored v kept o) (hp : s.pools id = some p)
    (hn : n < h.order.K) (pk : kept n = some x) {r} (rb : Rebuilt id b n h sum seeds r s.table)
    (e : Tested i n h v o seeds os r.1 (pickAt g h.order.rules k v.mu (sum - ∑ l ∈ h.set, r.2 l)) x) : Picked g k s id p b n i (v.msg, v.e) x := by
  obtain ⟨q, hq, a0, a1, vw, hv, a2⟩ := H.scoredAt hh st
  obtain rfl : q = p := Option.some.inj (hq.symm.trans hp)
  obtain ⟨cms, root, b1, b2, b3⟩ := rb.1 _ e.1
  have hi : i ∈ h.set := a0 ▸ (H.pools id q hq).size.2.2 (H.made_tag (H.view_made hv) hq).2.2.1
  refine ⟨(a2 n (a1 ▸ hn) x pk).2, cms, root, seeds, sum, r.2, b1, a0 ▸ b2, a0 ▸ rb.2, a1 ▸ b3, ?_, ?_⟩
  · rw [← a0, ← a1, ← vw.2.1]; exact e.2.2.2.2
  · rw [← (b2 i hi).2, e.2.1]; exact vw.2.2
/-- The pool with one more proved statement. -/
abbrev proving (p : Pool Γ) (x : Claimed Γ) (r : ℤ) : Pool Γ := { p with proved := update p.proved x (some r) }
theorem Sane.proved (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {y out} (al : (model Γ N.a N.s).allows t.1 i run y)
    (hh : (t.2 i).pools id = some h) (hp : s.pools id = some p) (st : h.stage b = .scored v kept o) (hn : n < h.order.K) (pk : kept n = some x)
    (e : os i = o n ∧ h.order.line.InWindow (∑ l ∈ h.set, os l)) (pic : Picked g k s id p b n i (v.msg, v.e) x) {u} (hu : p.links = some u) :
    Sane U Z j g N k (t.step i run y out ((t.2 i).staged id h b (.proved v.ct n x os (u (h.order.number b n / 4) i))))
      (s.put id (proving p ⟨h.order.number b n, i, v.ct, x, o n, u (h.order.number b n / 4) i⟩ 0)) c := by
  obtain ⟨hi, q, hq, h1, h2, h3, h4⟩ := H.ledgers i id h hh
  obtain rfl := Option.mem_unique hp hq
  obtain ⟨q, hq, -, -, vw, hv, sent⟩ := H.scoredAt hh st
  obtain rfl := Option.mem_unique hp hq
  rw [h2] at e hn ⊢
  have ok := H.pools id p hp
  obtain ⟨ht, -, hj, -⟩ := H.made_tag (H.view_made hv) hp
  set w : Claimed Γ := ⟨p.order.number b n, i, v.ct, x, o n, u (p.order.number b n / 4) i⟩ with hw
  have A : Follows p (proving p w 0) := follows_proved w 0
  have A' : ∀ q ∈ s.pools id, Follows q (proving p w 0) := fun q hq => Option.mem_unique hp hq ▸ A
  have F : Frame t s c (t.step i run y out ((t.2 i).staged id h b (.proved v.ct n x os w.link))) (s.put id (proving p w 0)) c :=
    ⟨rfl, events_step _, used_put fun y hy b' e => ?_, busy_put fun y hy b' e => ?_, .refl _, .refl _, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, ⟨rfl, rfl⟩, after_put A'⟩
  rotate_left
  · obtain rfl := Option.mem_unique hh hy
    exact (update_off fun c => by rw [c, st] at e; cases e).trans e
  · obtain rfl := Option.mem_unique hh hy
    by_cases c : b' = b
    · subst c; exact update_on.trans_ne nofun
    · exact (update_off c).trans_ne e
  have names (l id') : ((t.step i run y out ((t.2 i).staged id h b (.proved v.ct n x os w.link))).2 l).pools id' ≠ none ↔
      (t.2 l).pools id' ≠ none := by
    rw [staged_eq, pools_put]; split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; simp [hh]
    · rfl
  refine H.frame F (fun id' q hq => ?_) (fun i' id' y hy => ?_)
    (fun i' r M e => (H.approved i' r M (by rwa [staged_eq, approved_put] at e)).mono (events_step _)) (H.joins_le al _)
    (H.placedPut A' fun _ e => ⟨p, hp, e⟩) H.unique H.fresh
  · by_cases c : id' = id
    swap
    · exact H.poolSame hT F ((update_off c).symm.trans hq) fun l _ => names l id'
    subst c; obtain rfl := Option.mem_unique hq put_mem
    refine H.poolOk hT F hp A ok.size.2.2 ok.entries (fun l hl => ⟨(ok.hidden l hl).1, (ok.hidden l hl).2.1.trans (names l _).symm,
      fun e => ((ok.hidden l hl).2.2 e).imp_left (joins_mono F.events ·)⟩) (absurd · ht) (fun _ _ e e' => by simp [e] at e')
      (fun _ e e' => absurd e e') (fun y _ e e' => ?_) fun y r hl e => .inl ((update_off fun c => hi (by rw [c] at hl; exact hl)).symm.trans e)
    obtain rfl : y = w := by_contra fun c => e' ((update_off c).trans e)
    exact ⟨ok.size.2.2 hj, b, n, _, ⟨rfl, hn⟩, vw.1, (sent n hn x pk).1, pic, u, hu, rfl⟩
  · rw [staged_eq, pools_put] at hy
    split_ifs at hy with c
    · obtain ⟨rfl, rfl⟩ := c; cases hy
      refine ⟨hi, _, put_mem, h1, h2, h3, fun b' => ?_⟩
      by_cases c : b' = b
      · subst c; simp only [update_self]
        exact ⟨⟨h1 ▸ e.2, by rw [e.1]; exact (update_self w (some 0) p.proved).trans_ne (Option.some_ne_none _), hn⟩, fun _ => (h4 b').2 (st ▸ nofun)⟩
      · simp only [update_of_ne c]
        exact ⟨F.stage A (fun _ => ht) H.view_made (fun y _ e₁ e => (update_off fun e' => c (by
          rw [← e₁, e']; exact p.order.number_div hn)).trans e) (h4 b').1, (h4 b').2⟩
    · refine H.heldSame F hy fun q h₁ q' h₂ y e₁ e => ?_
      by_cases c' : id' = id
      · subst c'; obtain rfl := Option.mem_unique h₂ put_mem; obtain rfl := Option.mem_unique hp h₁
        exact (update_off fun e' => c ⟨by rw [← e₁, e'], rfl⟩).trans e
      · exact Option.mem_unique h₁ ((update_off c').symm.trans h₂) ▸ e
theorem quartet_lt {B : Order Γ} (h : n < B.size) : n / 4 < B.quartets := by unfold Order.quartets; omega
theorem now_prove (hp : R.1.1.pools id = some p) (ht : p.tossed ≠ none) (hn : n < p.order.size) (ct y) : nowOp U Z j g N d a K i (.prove id n ct x y) R =
    .pure (p.links.elim (none, R) fun u => (some (u (n / 4) i), R.put id (proving p ⟨n, i, ct, x, y, u (n / 4) i⟩ 0) R.2)) := by
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 ht
  rw [now_op]
  simp only [midOp, midCheck_eq, poolFor, Ask.pool, hp, Option.elim_some, Pool.serve, hτ, if_pos (quartet_lt hn), map_pure, pure_bind, put_same hp,
    lawWith_pure, PMF.pure_map]
  cases p.links
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some, hp]; rfl
theorem kind_six {x : Move (scheme Γ)} (hx : kind x = 6) : ∃ i run id b n sum path seeds os, x = .step i run (.inr (.prove id b n sum path seeds os)) := by
  unfold kind at hx
  split at hx <;> first | exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | cases hx

theorem saneAt6 : SaneAt 6 := by
  intro Γ hρ U Z j g N d a K x hx
  have hT := rows_T hρ
  obtain ⟨i, run, id, b, n, sum, path, seeds, os, rfl⟩ := kind_six hx
  refine keepsSane_step fun t R H hi al r hr => ?_
  by_cases no : ∀ h v kept o, (t.2 i).pools id = some h → h.stage b = .scored v kept o → ¬ n < h.order.K
  · rw [control_prove_no no] at hr; rw [mem_lawWith_pure.1 hr]; exact .inr (H.refused hT al)
  push Not at no
  obtain ⟨h, v, kept, o, hh, st, hn⟩ := no
  rw [control_prove hh st hn] at hr
  obtain ⟨⟨w, R⟩, hw, hr⟩ := mem_lawWith_seq.1 hr
  obtain e | ⟨H, rb⟩ := (fills_reads _).sane hT H _ hw
  · exact .inl (set_run _ e r hr)
  refine .inr ?_
  rw [lawWith_seq, lawWith_steer (now_act_hash g U Z j N d a K i · R), PMF.pure_bind] at hr
  obtain ⟨p, hp, -, a1, -, hv, -⟩ := H.scoredAt hh st
  have spent {out} := H.usedUp (out := out) hT al hh hv (st ▸ nofun)
  unfold proveEnd at hr
  rcases pk : kept n with _ | x <;> simp only [pk, Option.elim] at hr
  · rw [mem_lawWith_pure.1 hr]; exact spent
  split_ifs at hr with e
  swap
  · rw [mem_lawWith_pure.1 hr]; exact spent
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨ht, -, -, hb, -⟩ := H.made_tag (H.view_made hv) hp
  rw [op, lawWith_call, show nowHost U Z g N d a j K (.act i (.prove ..)) R = _ from
    now_prove hp ht (by rw [a1]; exact p.order.number_lt hb (a1 ▸ hn)) ..] at hy
  rw [(PMF.mem_support_pure_iff ..).1 hy]
  rcases hu : p.links with _ | u
  · exact spent
  · exact H.proved hT al hh hp st hn pk ⟨e.2.2.1, e.2.2.2.1⟩ (H.pickedAt hh st hp hn pk rb e) hu

end Glaze.Game.Joined.Sess
