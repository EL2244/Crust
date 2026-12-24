import GyreHelped.Links.Proof.Hide.Clean
/-! # Skipping unmade MACs costs one guess for each test -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {α β : Type} (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n))

theorem fresh_link {made : Prop} (m : ¬ made) (K r a b n e e' c) (g g' : Key → α) :
    Fresh (g <$> tested false made (.link K r a b n e e' c : Read N κ) rfl) (g' <$> tested true made (.link K r a b n e e' c) rfl)
      (.inr (.link r a b n e e' c)) g (g' 0) := by
  refine ⟨id, (·.add (.inr (.link K r a b n e e' c))), (PMF.map_id _).symm, fun s T ψ hT => ?_, fun s => ?_⟩
  · simp only [tested, or_true, if_true, rd, serve_map, serve_call, noted, erase, priv, mean_lawWith_map, lawWith_call]
    rw [ro_none _ hT, mean_map]; rfl
  · simp only [tested, m, Bool.true_eq_false, or_false, if_false, skip, serve_map, serve_call, noted, erase, map_pure]
theorem fresh_tag {made : Prop} (m : ¬ made) (K r a b t) :
    Fresh (tested false made (.tag K r a b t : Read N κ) rfl) (tested true made (.tag K r a b t) rfl) (.inr (.tag r a b t)) id 0 := by
  refine ⟨id, (·.add (.inr (.tag K r a b t))), (PMF.map_id _).symm, fun s T ψ hT => ?_, fun s => ?_⟩
  · simp only [tested, or_true, if_true, rd, serve_map, serve_call, noted, erase, priv, mean_lawWith_map, lawWith_call]
    rw [ro_none _ hT, mean_map]; rfl
  · simp only [tested, m, Bool.true_eq_false, or_false, if_false, skip, serve_map, serve_call, noted, erase, map_pure]
theorem tested_made {made : Prop} (m : made) (a : Read N κ) (h) : tested false made a h = tested true made a h := by
  simp only [tested, m, true_or, if_true]
theorem off_tested {w : Cell N κ} {f made} {a : Read N κ} {h} (e : cellOf (.inl a) ≠ some w) : Off w (tested f made a h) := by
  unfold tested; split
  · exact Off.map _ ⟨e, fun _ => trivial⟩
  · exact Off.map _ ⟨by simp [cellOf], fun _ => trivial⟩
def Clean (u : Inner N κ) (T : Tab₃ N κ) : Prop := ∀ w, T w ≠ none → Made u.1.1.made w
theorem full_seq (f x) (u : Inner N κ) (K : x.Reply × Inner N κ → Tables N κ β) :
    full z f x u >>= K = (sym z f x u.1).serve noted u.2 >>= fun r => K (r.1.1, r.1.2, r.2) := bind_map_left ..
theorem near_test (hN : N.honest ⊆ N.members) {u : Inner N κ} {T} (h : Clean u T) (r me S t τ) (K) {φ : β → ℝ≥0∞} (h1 : ∀ b, φ b ≤ 1) :
    val (full z false (.test r me S t τ) u >>= K) φ T ≤ val (full z true (.test r me S t τ) u >>= K) φ T + ε := by
  obtain ⟨⟨b, l⟩, s⟩ := u
  rw [full_seq, full_seq]
  simp only [sym]
  split_ifs with lk
  swap; · exact le_self_add
  have key (p) (hp : p ∈ N.honest) : ∃ k, b.ends.key r me p (.inr (t p)) = some k := by
    unfold Ends.key; cases e : b.ends r me <;> simp [e] at lk ⊢; exact hN hp
  simp only [serve_seq, serve_pure, bind_assoc, pure_bind]
  by_cases all : ∀ p ∈ S ∩ N.honest, .tag r p me (t p) ∈ b.made
  · refine le_of_eq_of_le ?_ le_self_add
    congr 3
    · congr 1; funext p
      split
      · congr 1; funext k; split
        · exact tested_made (all p (mem_inter.2 ⟨‹_›, ‹_›⟩)) ..
        · rfl
      · rfl
    · simp only [eq_true all, true_or]
  push_neg at all
  obtain ⟨p₀, hp₀, no⟩ := all
  refine near_eachOf _ _ (fun p => if p ∈ S ∩ N.honest ∧ .tag r p me (t p) ∉ b.made then some (.inr (.tag r p me (t p))) else none)
    (fun _ => id) (fun _ => 0) (fun p w e => ?_) (fun p e => ?_) (fun p p' w ne e => ?_) (i := p₀) (by simp only [hp₀, no]; rfl)
    (fun v => τ = ∑ p, v p) (fun v k hk k' hk' => ?_) _ _ (fun v s hv => ?_) h1 s T fun p w e => ?_
  · split at e
    swap; · cases e
    next c =>
      cases e
      obtain ⟨k, hk⟩ := key p (mem_inter.1 c.1).2
      simp only [(mem_inter.1 c.1).1, (mem_inter.1 c.1).2, hk, Option.elim, if_true]
      exact fresh_tag c.2 ..
  · split
    · congr 1; funext k; split
      · refine tested_made (by_contra fun c => ?_) ..
        rw [if_pos ⟨mem_inter.2 ⟨‹_›, ‹_›⟩, c⟩] at e; cases e
      · rfl
    · rfl
  · split at e
    swap; · cases e
    cases e
    split
    · cases b.ends.key r me p' (.inr (t p')) with
      | none => trivial
      | some k =>
        simp only [Option.elim]; split
        · refine off_tested fun e => ne ?_
          simp only [cellOf, Read.cell, Option.map_some, Option.some.injEq, Sum.inr.injEq, Hidden.tag.injEq] at e
          exact e.2.1
        · exact ⟨by simp [cellOf, Read.cell], fun _ => trivial⟩
    · trivial
  · simp only [Set.mem_setOf_eq, id, sum_update_of_mem (mem_univ p₀)] at hk hk'
    exact add_right_cancel (hk.symm.trans hk')
  · have : ¬ ∀ p ∈ S ∩ N.honest, Hidden.tag r p me (t p) ∈ b.made := fun c => no (c p₀ hp₀)
    simp only [eq_false hv, eq_false this, and_false, Bool.true_eq_false, or_false, false_and]
  · split at e
    swap; · cases e
    next c => cases e; by_contra d; exact c.2 (h _ d)
section Third
variable (f : Bool) (b : Book N κ) (r : N.R) (σ : Fin Slots.n) (a : N.P) (cts : N.P → κ.CT) (tags lasting : N.P → Key)
  (names : N.P → Option (κ.CT × κ.CT)) (fresh : N.P → κ.EK)
/-- The cell of the MAC of step 2 that `a` tests for `p`. -/
def linkCell (p : N.P) : Hidden N κ := .link r p a ((names p).map .swap) (fresh p) (z.keys (some σ, a)).1 (cts p)
def okOf (p : N.P) : SCode N κ (Option Prop) := if p ∈ N.members.erase a then some <$> (if p ∈ N.honest then
    (fun τ => (linkCell z r σ a cts names fresh p ∈ b.made ∨ f = false) ∧ tags p = τ) <$> tested f (linkCell z r σ a cts names fresh p ∈ b.made)
      (.link (.endKey (r, false, a, p)) r p a ((names p).map .swap) (fresh p) (z.keys (some σ, a)).1 (cts p)) rfl
  else (fun (τ : Key) => tags p = τ) <$> rd (.pub (.link (lasting p) r p a (fresh p) (z.keys (some σ, a)).1 (cts p)) false)) else pure none
def afterOf (sent : N.P → Key) (l : List (N.R × N.P × Key)) (ok : N.P → Option Prop) : SCode N κ (Bool × SBook N κ) :=
  if ∀ p, ∀ y ∈ ok p, y then do
    let run ← peers a fun p => keyWith z true r σ a p (freshLink z σ a p (fresh p)) (sent p) (cts p)
    pure (true, { b with ends := b.ends.put r a (.linked lasting fun p => (run p).getD 0) }, l)
  else pure (false, { b with ends := b.ends.put r a .failed }, l)
variable {f b r σ a cts tags lasting names fresh}
theorem sym_third {sent l} (e : b.ends r a = .second lasting names fresh sent)
    (e' : N.slot Slots.n b.started r = some σ) : sym z f (.third r a cts tags) (b, l) =
    eachOf (okOf z f b r σ a cts tags lasting names fresh) >>= afterOf z b r σ a cts lasting fresh sent l := by
  simp only [sym, e, e']; rfl
theorem okOf_same {p} (h : p ∈ N.members.erase a → p ∈ N.honest → linkCell z r σ a cts names fresh p ∈ b.made) :
    okOf z false b r σ a cts tags lasting names fresh p = okOf z true b r σ a cts tags lasting names fresh p := by
  unfold okOf; split
  · split
    · have m := h ‹_› ‹_›
      rw [tested_made m]; simp only [m, true_or]
    · rfl
  · rfl
end Third
theorem near_third {u : Inner N κ} {T} (h : Clean u T) (hon : Hon u.1.1.ends) (r a cts tags) (K)
    {φ : β → ℝ≥0∞} (h1 : ∀ b, φ b ≤ 1) : val (full z false (.third r a cts tags) u >>= K) φ T ≤
      val (full z true (.third r a cts tags) u >>= K) φ T + drop u.1.1 (.third r a cts tags) * ε := by
  obtain ⟨⟨b, l⟩, s⟩ := u
  rw [full_seq, full_seq]
  cases e : b.ends r a <;> cases eσ : N.slot Slots.n b.started r
  case second.some lasting names fresh sent σ =>
    simp only [sym_third z e eσ, serve_seq, bind_assoc, drop, e, eσ]
    by_cases all : ∀ p ∈ N.members.erase a, p ∈ N.honest → linkCell z r σ a cts names fresh p ∈ b.made
    · rw [show okOf z false b r σ a cts tags lasting names fresh = okOf z true b r σ a cts tags lasting names fresh from
        funext fun p => okOf_same z (all p)]
      exact le_self_add
    push Not at all
    obtain ⟨p₀, hp₀, hh, no⟩ := all
    have op : (σ, a) ∈ Open b := mem_filter.2 ⟨mem_univ _, hon r a (by simp [e]), ⟨p₀, hh, (mem_erase.1 hp₀).1⟩,
      fun ⟨r', c, d⟩ => by cases slot_inj c eσ; simp only [e] at d⟩
    rw [if_pos op, Nat.cast_one, one_mul]
    refine near_eachOf (okOf z false b r σ a cts tags lasting names fresh) (okOf z true b r σ a cts tags lasting names fresh)
      (fun p => if p ∈ N.members.erase a ∧ p ∈ N.honest ∧ linkCell z r σ a cts names fresh p ∉ b.made then
        some (.inr (linkCell z r σ a cts names fresh p)) else none)
      (fun p k => some ((linkCell z r σ a cts names fresh p ∈ b.made ∨ false = false) ∧ tags p = k))
      (fun p => some ((linkCell z r σ a cts names fresh p ∈ b.made ∨ true = false) ∧ tags p = 0))
      (fun p w e => ?_) (fun p e => okOf_same z fun c d => ?_) (fun p p' w ne e => ?_) (i := p₀) (by rw [if_pos ⟨hp₀, hh, no⟩]; rfl)
      (fun v => ∀ p, ∀ y ∈ v p, y) (fun v k hk k' hk' => ?_) _ _ (fun v s hv => ?_) h1 s T fun p w e => ?_
    · split at e
      swap; · cases e
      next c =>
        cases e
        simp only [okOf, c.1, c.2.1, if_true, Functor.map_map]
        exact fresh_link c.2.2 ..
    · by_contra m; rw [if_pos ⟨c, d, m⟩] at e; cases e
    · split at e
      swap; · cases e
      cases e
      unfold okOf; split
      · refine Off.map _ ?_
        split
        · refine Off.map _ (off_tested fun e => ne ?_)
          simp only [linkCell, cellOf, Read.cell, Option.map_some, Option.some.injEq, Sum.inr.injEq, Hidden.link.injEq] at e
          exact e.2.1
        · exact Off.map _ ⟨by simp [cellOf, Read.cell], fun _ => trivial⟩
      · trivial
    · have a := hk p₀; have a' := hk' p₀
      rw [update_self] at a a'
      exact (a _ rfl).2.symm.trans (a' _ rfl).2
    · simp only [afterOf]
      rw [if_neg hv, if_neg fun c => ?_]
      have := c p₀ _ (by simp only [mask, if_pos (And.intro hp₀ (And.intro hh no)), Option.isSome_some, if_true]; rfl)
      simp [no] at this
    · split at e
      swap; · cases e
      next c => cases e; by_contra d; exact c.2.2 (h _ d)
  all_goals simp only [sym, e, eσ]; exact le_self_add
theorem near_step (hN : N.honest ⊆ N.members) {u : Inner N κ} {T} (h : Clean u T) (hon : Hon u.1.1.ends) (x K)
    {φ : β → ℝ≥0∞} (h1 : ∀ b, φ b ≤ 1) : val (full z false x u >>= K) φ T ≤
      val (full z true x u >>= K) φ T + ((Ask.guesses x).toNat + drop u.1.1 x : ℕ) * ε := by
  cases x
  case test => exact (near_test z hN h _ _ _ _ _ K h1).trans (by simp [Ask.guesses, drop])
  case third => exact (near_third z h hon _ _ _ _ K h1).trans (by simp [Ask.guesses])
  all_goals exact le_self_add
theorem full_keeps {u : Inner N κ} {T} (h : Clean u T) (hon : Hon u.1.1.ends) (x) :
    ∀ r ∈ (lawWith (ro Cell.law) (full z true x u) T).support, Clean r.1.2 r.2 ∧ Hon r.1.2.1.1.ends ∧
      #(Open r.1.2.1.1) + drop u.1.1 x ≤ #(Open u.1.1) := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  have g := lawWith_leaves (leaves_serve u.2 (sym_grows z x u.1.1 u.1.2)) _ y hy
  refine ⟨fun w hw => ((reads_sym z x u.1.1 u.1.2).fills _ _ y hy w hw).elim (fun e => (h w e).mono g.1) id, ?_, g.2⟩
  by_cases hx : isNonce x
  · cases x <;> simp only [isNonce, Bool.false_eq_true] at hx
    refine lawWith_leaves (leaves_serve (P := fun y => Hon y.2.1.ends) u.2 ?_) _ y hy
    obtain ⟨⟨b, l⟩, s⟩ := u
    simp only [sym]; split_ifs
    exacts [lv_seq _ fun _ => lv_map _ fun _ => hon, hon]
  · exact (lawWith_leaves (leaves_serve u.2 (sym_keeps z true x hx u.1.1 u.1.2 hon)) _ y hy).2
theorem scrub_run (hN : N.honest ⊆ N.members) (c : Prog (Ask N κ) Ask.Reply α) {q : ℕ} (hc : c.Calls Ask.guesses q)
    {φ : α × Inner N κ → ℝ≥0∞} (h1 : ∀ y, φ y ≤ 1) {u : Inner N κ} {T} (h : Clean u T) (hon : Hon u.1.1.ends) :
    val (c.serve (full z false) u) φ T ≤ val (c.serve (full z true) u) φ T + (q + #(Open u.1.1) : ℕ) * ε := by
  induction c generalizing q u T with
  | ret y => exact le_self_add
  | draw l k ih =>
    show mean (PMF.bind _ _) _ ≤ mean (PMF.bind _ _) _ + _
    rw [mean_bind, mean_bind, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hc b) h hon
  | ask x k ih =>
    refine (near_step z hN h hon x (fun r => (k r.1).serve (full z false) r.2) h1).trans ?_
    show _ ≤ val (_ >>= _) _ _ + _
    rw [val_seq, val_seq, ← mean_add_const, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨c, o, le⟩ := full_keeps z h hon x r hr
    refine (add_le_add (ih r.1.1 (hc.2 _) c o) le_rfl).trans ?_
    rw [add_assoc, ← add_mul, ← Nat.cast_add]
    have := hc.1
    exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)
theorem open_le (b : Book N κ) : #(Open b) ≤ Fintype.card (N.Link Slots.n) := by
  have (x : Open b) : ∃ y : (N.Link Slots.n), y.1.1 = x.1.1 ∧ y.1.2.2.1 = x.1.2 := by
    obtain ⟨-, h, ⟨p, hp, ne⟩, -⟩ := mem_filter.1 x.2
    exact ⟨⟨(x.1.1, false, x.1.2, p), h, hp, ne.symm⟩, rfl, rfl⟩
  choose f hf using this
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective f fun x y e => Subtype.ext (Prod.ext (by rw [← (hf x).1, e, (hf y).1]) (by rw [← (hf x).2, e, (hf y).2]))
theorem scrubs : Scrubs := fun N κ B Q z φ hN hB => by
  rw [mean_run₃ z false B fun y => ind (φ y), mean_run₃ z true B fun y => ind (φ y)]
  refine (scrub_run z hN _ (hB _) (fun _ => ind_le_one _) (fun _ h => (h rfl).elim) fun _ _ h => (h rfl).elim).trans ?_
  rw [← Nat.cast_add]
  exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (Nat.add_le_add_left (open_le _) _)) _)
end GyreHelped.Links.Hide
