import ExactSeeds.Joined.Proof.CarriesViewStep
/-! # An honest batch with carried wires: its end, and the steps on the oracle -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.View
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof SeedEngine.Proof.Game SeedEngine.Proof.Honest
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {p : Later G} {hid : G.Table} {ν : G.H → G.Dg} {v : G.View}
  {a : G.Replies} {o : G.H → G.Sent}
theorem replies_last (hP : p.prog.Shape X) (h : Along p hid v a) (e : v.len = p.prog.last) :
    p.prog.replies v.seen = p.prog.inView a := by
  rw [h.replies]
  funext x
  have := hP.round_last x
  exact if_pos (by omega)
theorem plain_true {t : G.Sets → G.Stream} (hP : p.prog.Shape X) (h : p.Follows t a p.prog.span) {x : G.Place}
    (hx : p.prog.role x = .idle ∨ Plain p.prog x) : p.prog.inView a x = p.prog.truth (p.hand t) p.priv (p.prog.inView a) x := by
  obtain ⟨d, -, h⟩ := h
  have := h x (hP.places x).2
  rcases hx with r | ⟨j, b, r⟩ | ⟨S, φ, r⟩ | ⟨how, S, φ, r⟩ <;>
  · simp only [r] at this
    rw [← this]
    exact if_pos (by simp only [Program.target, r])
/-- On a whole view with true ties each target passes its test. -/
theorem along_verdict (ok : G.Ok) (hP : p.prog.Good N X) (fits : p.Fits) (h : Along p hid v a) (e : v.len = p.prog.last)
    (gap : p.prog.Linked → p.prog.gap (p.hand ((hid.mix p.known).src v.rid)) (p.prog.inView a) = 0) {w : G.H}
    (hw : w ∈ p.prog.targets) (ho : ∀ j, (o j).toward w =
      if j ∈ p.prog.preparers ∧ w ≠ j then (p.live ν j v).toward X (tab p hid j) w j else 0) (c : G.Rg) :
    (∑ j, (o j).toward w) c + (p.live ν w v).toward X (tab p hid w) w w c = 0 := by
  have sh := hP.shape
  have hr := replies_last sh h e
  have all : (∑ j, (o j).toward w) c + (p.live ν w v).toward X (tab p hid w) w w c =
      ∑ j ∈ insert w p.prog.preparers, (p.live ν j v).toward X (tab p hid j) w j c := by
    rw [← add_sum_erase _ _ (mem_insert_self w _), add_comm, Finset.sum_apply,
      ← sum_subset (subset_univ ((insert w p.prog.preparers).erase w)) fun j _ hj => by
        rw [ho, if_neg fun k => hj (mem_erase.2 ⟨k.2.symm, mem_insert_of_mem k.1⟩)]; rfl]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    obtain ⟨ne, hj⟩ := mem_erase.1 hj
    rw [ho, if_pos ⟨(mem_insert.1 hj).resolve_left ne, ne.symm⟩]
  rw [all]
  by_cases hc : c ∈ X.rings p.prog
  swap
  · exact sum_eq_zero fun j _ => if_neg hc
  have zero (i : G.Tested) : ∑ s, p.prog.tested c none (vals p hid v.rid) v.seen i s = 0 :=
    true_tested ok hP e (vals_values fits _) (hid.mix p.known) rfl rfl fits.allowed
      (fun y hy hw => h.real y hy hw (e ▸ Honest.when_le sh y))
      (fun x hx => by rw [hr]; exact plain_true sh (follows_span sh h e) (.inr hx)) (fun l => by rw [hr]; exact gap l) c i
  have each (j : G.H) (hj : j ∈ insert w p.prog.preparers) : (p.live ν j v).toward X (tab p hid j) w j c =
      (if j ∈ p.prog.preparers then
        p.prog.blinded c (some j) (world p hid ν v j) v.seen fun U => (tab p hid j).blind v.rid U w c else 0) +
      ∑ l ∈ (insert w p.prog.preparers).erase j, signed j l ((hid.mix p.known).verdict v.now w s(j, l) c) := by
    have : p.prog.ends w j = (insert w p.prog.preparers).erase j := by
      unfold Program.ends
      split_ifs with k
      · rfl
      · obtain rfl := (mem_insert.1 hj).resolve_right k
        exact (erase_insert k).symm
    rw [← this]
    simp only [← tab_verdict (p := p) (hid := hid) j]
    exact if_pos hc
  rw [sum_congr rfl each, sum_add_distrib, Pad.sum_signed _ fun b => (hid.mix p.known).verdict v.now w b c, add_zero,
    sum_ite_mem, inter_eq_right.2 (subset_insert _ _),
    sum_blinded ok sh (spread ok fits ν v) (lasts fits ν v) (Set.subset_univ _) c v.seen _ (fun U => (hid.mix p.known).blind v.rid U w c)
      fun j _ U hU => by rw [tab_blind ok hU]]
  simp only [zero, mul_zero, sum_const_zero]
variable {T T' T₀ : Tb G} {s : G.Real × Tb G}
/-- The call is for a name or for the chain. -/
def Chief : G.Hash → Prop
  | .name _ | .chain .. => True
  | _ => False
/-- The table grows, and at no call for a name or for the chain. -/
def Keeps (T T' : Tb G) : Prop := Grows T T' ∧ ∀ z, Chief z → T' z = T z
theorem Keeps.refl (T : Tb G) : Keeps T T := ⟨.refl T, fun _ _ => rfl⟩
theorem Keeps.trans {T'' : Tb G} (h : Keeps T T') (k : Keeps T' T'') : Keeps T T'' :=
  ⟨h.1.trans k.1, fun z c => (k.2 z c).trans (h.2 z c)⟩
theorem orc_keeps {z : G.Hash} (hz : ¬ Chief z) {r} (hr : r ∈ (orc G z T).support) : Keeps T r.2 :=
  ⟨(orc_grows hr).1, fun y c => by rw [(mem_ro _ hr).1, update_of_ne (by rintro rfl; exact hz c)]⟩
theorem grow_support (g : G.Dg) (j : G.H) (f : ℕ → (ℕ → G.K.Λ) → G.K.Λ × G.K.Λ)
    (hf : ∀ i z z', (∀ k < i, z k = z' k) → f i z = f i z') : ∀ (n : ℕ) (T : Tb G),
    ∀ r ∈ (lawWith (orc G) (grow call g j (fun i z => pure (f i z)) n) T).support,
      Keeps T r.2 ∧ Grown r.2 g j (fun i => f i r.1.2.1) n r.1.1 r.1.2.1
  | 0, T, r, hr => by obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.refl _, .zero⟩
  | n + 1, T, r, hr => by
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨k, w⟩ := grow_support g j f hf n T y hy
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    have kb := orc_keeps id hb
    have same (i) (hi : i ≤ n) : f i y.1.2.1 = f i (update y.1.2.1 n b.1.2) :=
      hf _ _ _ fun k hk => (update_of_ne (by omega) _ _).symm
    refine ⟨k.trans kb, .succ (grown_congr (w.mono kb.1) fun i hi => same i hi.le) ?_⟩
    rw [← same n le_rfl]
    exact (orc_grows hb).2
theorem trees_support (P : G.Program) (g : G.Dg) (m : G.Msg) : ∀ (l : List G.H) (T : Tb G),
    ∀ r ∈ (lawWith (orc G) (trees call P g m l) T).support,
      Keeps T r.2 ∧ ∀ j ∈ l, ∃ d, Grown r.2 g j (m.part j) (parts (P.layers j)) d (r.1 j)
  | [], T, r, hr => by obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.refl _, fun _ h => by cases h⟩
  | i :: l, T, r, hr => by
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨k, w⟩ := grow_support g i (fun n _ => m.part i n) (fun _ _ _ _ => rfl) _ T y hy
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨k', w'⟩ := trees_support P g m l _ b hb
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨k.trans k', fun j hj => ?_⟩
    by_cases e : j = i
    · subst e; exact ⟨_, by simpa only [update_self] using w.mono k'.1⟩
    · simpa only [update_of_ne e] using w' j ((List.mem_cons.1 hj).resolve_left e)
theorem tail_support (P : G.Program) (j : G.H) (v : G.View) (m : G.Msg) (a : G.Dg × G.Coins × G.Tail) :
    ∀ r ∈ (lawWith (orc G) (tail P j v m a) T).support, Keeps T r.2 ∧ ∃ o z,
      (v.len + 1 = P.tied + 4 → ∀ j ∈ P.dealers, ∃ d, Grown r.2 v.now j (m.part j) (parts (P.layers j)) d (z j)) ∧
      r.1 = if (v.len + 1 ≤ P.depth ∧ ¬ P.test (v.len + 1) (P.pub (P.replies
        (View.seen ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩)))) ∨
          (j ∈ P.preparers ∧ Hits P (v.len + 1) (P.coins (v.len + 1) a.2)) then none
        else some ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩ := by
  have e : tail P j v m a = (if P.Linked ∧ v.len + 1 = P.tied + 1 then P.expand false <$> call (Hash.coin v.rid false (m (.coin false)))
      else if P.Linked ∧ v.len + 1 = P.tied + 3 then P.expand true <$> call (Hash.coin v.rid true (m (.coin true))) else pure 0) >>= fun o =>
      (if v.len + 1 = P.tied + 4 then trees call P v.now m P.dealers.toList else pure 0) >>= fun z =>
      (pure (if (v.len + 1 ≤ P.depth ∧ ¬ P.test (v.len + 1) (P.pub (P.replies
        (View.seen ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩)))) ∨
          (j ∈ P.preparers ∧ Hits P (v.len + 1) (P.coins (v.len + 1) a.2)) then none
        else some ⟨v.rid, v.steps ++ [(⟨m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩) : Prog G.Hash (Hash.Ans G) (Option G.View)) := by
    unfold SeedEngine.Proof.Honest.tail
    dsimp only
    split_ifs <;> rfl
  intro r hr
  rw [e] at hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  have k1 : Keeps T x.2 := by
    split_ifs at hx
    · obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hx
      exact orc_keeps (z := .coin _ false _) id (lawWith_call (orc G) _ _ ▸ hb)
    · obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hx
      exact orc_keeps (z := .coin _ true _) id (lawWith_call (orc G) _ _ ▸ hb)
    · obtain rfl := mem_lawWith_pure.1 hx; exact .refl _
  split_ifs at hy with h4
  · obtain ⟨k2, w⟩ := trees_support P _ m _ _ y hy
    exact ⟨k1.trans k2, _, _, fun _ j hj => w j (mem_toList.2 hj), rfl⟩
  · obtain rfl := mem_lawWith_pure.1 hy
    exact ⟨k1, _, _, fun e => absurd e h4, rfl⟩
/-- What a party sends. -/
theorem send_support (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) :
    ∀ r ∈ (lawWith (orc G) (L.send X t j y) T).support, Keeps T r.2 ∧
      if L.view.len < L.req.prog.last then ∃ z, r.1 = (.round (L.message t j y z), { L with sent := L.message t j y z }) ∧
        (L.view.len + 1 = L.req.prog.tied + 4 → j ∈ L.req.prog.dealers →
          ∃ d, Grown r.2 L.view.now j ((L.message t j y z).part j) (parts (L.req.prog.layers j)) d z)
      else r.1 = (.verdict fun w => if j ∈ L.req.prog.preparers ∧ w ∈ L.req.prog.targets ∧ w ≠ j then L.toward X t w j else 0, L) := by
  intro r hr
  unfold Live.send at hr
  dsimp only at hr
  split_ifs at hr ⊢ with h1 h2
  · obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨g, hg, rfl⟩ := mem_lawWith_map.1 hx
    obtain rfl := mem_lawWith_pure.1 hr
    obtain ⟨k, w⟩ := grow_support L.view.now j (fun i z => (L.message t j y z).part j i) (fun i z z' hz => by
      unfold Msg.part Live.message
      dsimp only
      split_ifs
      exacts [listed_coins (i := ⟨i, by assumption⟩) hz .., rfl, rfl, rfl]) _ T g hg
    exact ⟨k, _, rfl, fun _ _ => ⟨_, w⟩⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨.refl _, _, rfl, fun a b => absurd ⟨a, b⟩ h2⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨.refl _, rfl⟩
variable (p hid) in
/-- The streams and the store stand, and the table has grown at no call of the chain. -/
structure Glob (T₀ : Tb G) (s : G.Real × Tb G) : Prop where
  hid : s.1.hid = hid
  known : s.1.known = some fun _ => p.known
  store : s.1.store = p.lasting
  keeps : Keeps T₀ s.2
theorem Glob.table (h : Glob p hid T₀ s) {P : G.Program} : s.1.table P = hid.mix p.known := by
  rw [Real.table, h.hid, h.known]; rfl
theorem Glob.now (h : Glob p hid T₀ s) : Glob p hid s.2 s := ⟨h.hid, h.known, h.store, .refl _⟩
variable (X p hid ν v a) in
/-- The party has sent what its code gives on the view. -/
def Said (T : Tb G) (j : G.H) (m : G.Sent) : Prop :=
  if j ∈ p.prog.targets then
    if v.len < p.prog.last then ∃ z, m = .round (msgOf p hid ν v a j z) ∧ (v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
      ∃ d, Grown T v.now j ((msgOf p hid ν v a j z).part j) (parts (p.prog.layers j)) d z)
    else m = .verdict fun w => if j ∈ p.prog.preparers ∧ w ∈ p.prog.targets ∧ w ≠ j then
      (p.live ν j v).toward X (tab p hid j) w j else 0
  else m = .stop
variable (p ν v) in
/-- The run holds the view and the message. -/
def Keeping (j : G.H) (m : G.Sent) (run : G.Run) : Prop :=
  ∃ u, run = .live { p.live ν j v with sent := u } ∧ (v.len < p.prog.last → u = m.msg)
variable (X p hid ν v a o) in
/-- All parties have sent on the view. -/
def Ready (s : G.Real × Tb G) : Prop :=
  ∀ j, Said X p hid ν v a s.2 j (o j) ∧ (p.Honest j → Keeping p ν v j (o j) (s.1.runs j p.run))
theorem said_of_send {j : G.H} (hj : j ∈ p.prog.targets) (u : G.Msg) : ∀ r ∈ (lawWith (orc G)
    (Live.send X { p.live ν j v with sent := u } (tab p hid j) j (entryAt p hid v.rid a j (v.len + 1))) T).support,
      Keeps T r.2 ∧ Said X p hid ν v a r.2 j r.1.1 ∧ Keeping p ν v j r.1.1 (.live r.1.2) := by
  intro r hr
  obtain ⟨k, h⟩ := send_support _ _ _ _ r hr
  refine ⟨k, ?_⟩
  rw [Said, if_pos hj]
  by_cases lt : v.len < p.prog.last
  · obtain ⟨z, e, w⟩ := (if_pos lt).mp h
    rw [if_pos lt, e]
    exact ⟨⟨z, rfl, w⟩, _, rfl, fun _ => rfl⟩
  · rw [if_neg lt, (if_neg lt).mp h]
    exact ⟨rfl, u, rfl, fun c => absurd c lt⟩
theorem Ready.coins (h : Ready X p hid ν v a o s) (lt : v.len < p.prog.last) : ∃ z : G.H → ℕ → G.K.Λ,
    (∀ j, (o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j (z j) else 0) ∧
    ∀ j ∈ p.prog.targets, v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
      ∃ d, Grown s.2 v.now j ((o j).msg.part j) (parts (p.prog.layers j)) d (z j) := by
  have (j : G.H) : ∃ z, ((o j).msg = if j ∈ p.prog.targets then msgOf p hid ν v a j z else 0) ∧
      (j ∈ p.prog.targets → v.len + 1 = p.prog.tied + 4 → j ∈ p.prog.dealers →
        ∃ d, Grown s.2 v.now j ((o j).msg.part j) (parts (p.prog.layers j)) d z) := by
    have := (h j).1
    unfold Said at this
    split_ifs at this ⊢ with ht
    · obtain ⟨z, e, w⟩ := this
      rw [e]
      exact ⟨z, rfl, fun _ => w⟩
    · rw [this]
      exact ⟨0, rfl, fun c => absurd c ht⟩
  choose z h1 h2 using this
  exact ⟨z, h1, h2⟩
/-- The outputs of the last view are sharings of degree `f`. -/
theorem out_shares (ok : G.Ok) (hP : p.prog.Shape X) (fits : p.Fits) {k x u} (hu : p.prog.out k x = some u) (e : G.Replies) :
    (G.kind k).pts.Shares ((G.kind k).slot u.wire.slot) Set.univ G.f
      (fun j => p.prog.wire u.wire (some j) (world p hid ν v j).toHand e) (p.prog.wire u.wire none (vals p hid v.rid).toHand e) ∧
    p.prog.wire u.wire none (vals p hid v.rid).toHand e ∈ (G.kind k).W :=
  wire_shares (spread ok fits ν v) (hP.outputs k x u hu).1 e
end ExactSeeds.Joined.Proof.Carry.View
