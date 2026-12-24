import Nunatak.Engine.Proof.Delivers.Finish
/-! # An honest batch is delivered

The schedule with the honest dealer, or with a corrupt dealer that adds no difference, ends with the batch delivered. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

theorem find_range (sd : Sid) (b : ℕ) {n k : ℕ} (hk : k < n) (p : (Sid × ℕ) × ℕ → Bool) (hp : ∀ x, p x ↔ x.1 = (sd, k)) :
    ((List.range n).map fun j => ((sd, j), b + j)).find? p = some ((sd, k), b + k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.find?_append]
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with h | rfl
    · rw [ih h]; rfl
    · rw [List.find?_eq_none.2 fun x hx => ?_]
      · simp [(hp ((sd, k), b + k)).2 rfl]
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        rw [List.mem_range] at hj
        rw [hp]
        exact fun e => absurd (Prod.mk.inj e).2 hj.ne
theorem joined_congr (A : Mat) (piece : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey)
    (rq : Request) (sd : Sid) {z z' : RState F M} (h : z'.index = z.index) (st : Protocol.State M) :
    joined A piece Fpr key rq sd z' st = joined A piece Fpr key rq sd z st := by
  simp only [joined, RState.indexOf, h]

/-- A call of the name oracle. -/
def isName : Call F M → Bool | .sid _ => true | _ => false
/-- The program draws nothing and calls no name. -/
def Plain {α : Type} : Ask F M α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => isName x = false ∧ ∀ v, Plain (k v)
theorem plain_prog (d : Deal F M) : Plain d.prog := by
  repeat refine ⟨rfl, fun _ => ?_⟩
  trivial

namespace Ctx
variable {G : Ctx F M}
/-- The batch was delivered, and each other name that the engine had not met, it still has not met. -/
structure Done (G : Ctx F M) (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) (z' : RState F M)
    (st' : Protocol.State M) : Prop where
  delivered : Delivered G.a.2 G.piece G.Fpr G.key rq sd z st z' st'
  unused : ∀ s', s' ≠ sd → s' ∉ rq.plan.old.map (·.1) → Unused z s' → Unused z' s'

theorem mem_keepList {rq : Request} {sd : Sid} {i : Signer} {x : Kept} (h : x ∈ G.keepList rq sd i) :
    x.2.1 = sd ∧ x.2.2.2.2 = gOf fun K => (G.prf rq K sd).nonce (toCap x.2.2.1) := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact ⟨rfl, rfl⟩
theorem done_of_final {e : Ex F M} {z₀ z z' : RState F M} {st st' : Protocol.State M} {gs : Option (Fin 6 → B64)}
    (stock : ∀ x ∈ e.rq.plan.old, InStock G.Fpr G.key z₀ st e.rq.plan.roles x) (hu : Unused z₀ e.sd) (k : Keeps z₀ z)
    (n : Notes (NewBytes z₀ e.rq) z₀ e.rq e.sd z) (f : Final o G e z₀.runs gs z st z' st') : Done G e.rq e.sd z₀ st z' st' := by
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := hu
  have hkept : z'.kept = z₀.kept ++ G.keepList e.rq e.sd 0 ++ G.keepList e.rq e.sd 1 := by rw [f.kept, k.kept]
  have hdrop : z'.dropped = z₀.dropped := f.dropped.trans k.dropped
  have hidx : z'.index = z₀.index ++ (List.range e.rq.plan.fresh).map fun k => ((e.sd, k), st.nonces.length + k) := by
    rw [f.index, k.index]
  have hst : st' = joined G.a.2 G.piece G.Fpr G.key e.rq e.sd z₀ st := f.st.trans (joined_congr _ _ _ _ _ _ k.index st)
  have hnew {x : Kept} (hx : x ∈ z'.kept) : x ∈ z₀.kept ∨
      x.2.1 = e.sd ∧ x.2.2.2.2 = gOf fun K => (G.prf e.rq K e.sd).nonce (toCap x.2.2.1) := by
    rw [hkept, List.mem_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    exacts [.inl hx, .inr (mem_keepList hx), .inr (mem_keepList hx)]
  have hn := n.quiet f.quiet
  refine ⟨⟨⟨_, _, f.runs, rfl, rfl, fun r hr => ?_, rfl, rfl, (e.last_lengths o).1, (e.last_lengths o).2⟩,
    f.settled.trans (congrArg (· ++ _) k.settled), hst, fun j hj => ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩,
    fun roles x hx => ⟨fun i => ⟨?_, ?_, ?_⟩, ?_⟩, fun h1 h2 => hn.slips ⟨h1, h2⟩ ⟨u6, u7, ?_⟩⟩, fun s' h1 h2 hs => ?_⟩
  · have hne (b) (hb : b ∈ (e.tr o (e.T + 12)).1 ∨ b ∈ (e.tr o (e.T + 12)).2) : b ≠ ⟨none, [], none, none, none⟩ := by
      obtain ⟨k', hk', rfl⟩ := e.mem_tr o _ b hb
      exact e.body_ne o (by omega)
    rw [List.mem_cons, List.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨rfl, e.run_request _ _ _ _, rfl, rfl, (e.stAt_last o ▸ Ex.delivered_one : (e.last o 0).delivered), rfl,
        fun h => hne _ (.inr h) rfl⟩
    · exact ⟨rfl, e.run_request _ _ _ _, rfl, rfl, Ex.delivered_two, rfl, fun h => hne _ (.inl h) rfl⟩
  · have : (e.rq.plan.roles (roleOf i), e.sd, j.val, e.rq.plan.roles, gOf fun K => (G.prf e.rq K e.sd).nonce j) ∈
        G.keepList e.rq e.sd i := List.mem_map.2 ⟨j.val, List.mem_range.2 hj, by rw [toCap_fin]⟩
    rw [hkept, List.mem_append, List.mem_append]
    rcases signer_cases i with rfl | rfl
    exacts [.inl (.inr this), .inr this]
  · rw [hdrop]; exact fun h => u4 _ h rfl
  · intro x hx _ h2 h3
    rcases hnew hx with h | h
    · exact absurd h2 (u3 x h)
    · rw [h.2, h3, toCap_fin]
  · refine ⟨st.nonces.length + j.val, ⟨e.rq.plan.roles, fun K => (G.prf e.rq K e.sd).nonce j,
      gOf fun K => (G.prf e.rq K e.sd).nonce j, fun _ => none, fun _ => false⟩, ?_, ?_, rfl, rfl, rfl⟩
    · rw [RState.indexOf, hidx, List.find?_append, List.find?_eq_none.2 fun x hx => ?_,
        find_range e.sd st.nonces.length hj _ fun x => decide_eq_true_iff]
      · rfl
      · exact fun h => u5 x hx (congrArg Prod.fst (of_decide_eq_true h))
    · rw [hst]
      simp only [joined, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, noncePiece, oldAt_fresh hj, toCap_fin]
  · rw [hkept]; exact List.mem_append_left _ (List.mem_append_left _ (hx.1 i).1)
  · rw [hdrop]; exact (hx.1 i).2.1
  · intro y hy h1 h2 h3
    rcases hnew hy with h | h
    · exact (hx.1 i).2.2 y h h1 h2 h3
    · exact absurd (h2.symm.trans h.1) (u3 _ (hx.1 i).1)
  · obtain ⟨a, m, h1, h2, h3⟩ := hx.2
    refine ⟨a, m, ?_, ?_, h3⟩
    · unfold RState.indexOf at h1 ⊢
      rw [hidx, List.find?_append]
      cases e0 : z₀.index.find? (·.1 = (x.1, x.2.val)) with
      | none => rw [e0] at h1; exact absurd h1 (by simp)
      | some y => rw [e0] at h1; exact h1
    · rw [hst]
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1).trans h2
  · intro h
    obtain ⟨x, hx, e0⟩ := List.mem_map.1 h
    exact u3 _ ((stock x hx).1 0).1 e0
  · obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hs
    refine ⟨fun r hr => ?_, ?_, fun x hx => ?_, hdrop ▸ v4, fun x hx => ?_, fun x hx => ?_, fun hx => ?_⟩
    · rw [f.runs, pair_mem] at hr
      rcases hr with hr | ⟨j, rfl⟩
      · exact v1 r hr
      · exact fun h => h1 (Option.some.inj h).symm
    · rw [f.settled, k.settled, List.mem_append, List.mem_singleton]
      exact fun h => h.elim v2 h1
    · exact (hnew hx).elim (v3 x) fun h => h.1 ▸ h1.symm
    · rw [hidx, List.mem_append] at hx
      rcases hx with hx | hx
      · exact v5 x hx
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact h1.symm
    · rcases hn.names x hx with h | rfl
      exacts [v6 x h, h1.symm]
    · exact (hn.read _ hx).elim v7 h2

variable [EarlyRule] (W : World)
theorem on_hash_any {α : Type} (p : Ask F M α) (z : RState F M) (st : Protocol.State M) :
    On o (fun r => r.2.2 = st ∧ r.2.1.runs = z.runs ∧ Keeps z r.2.1) ((Net.hash (W := W) p).serve (G.eng W) (z, st)) := by
  induction p generalizing z with
  | ret a => exact ⟨rfl, rfl, Keeps.refl z⟩
  | draw l k ih => exact fun b => ih b z
  | ask x k ih =>
    change On o _ (G.eng W (.inl (.inr x)) (z, st) >>= fun r => (Net.hash (W := W) (k r.1)).serve (G.eng W) r.2)
    rw [eng_call, on_bind, on_map, on_call]
    have h : (noted z x (o x)).runs = z.runs ∧ Keeps z (noted z x (o x)) := by
      cases x
      · exact ⟨named_runs .., named_kept .., named_dropped .., named_index .., named_settled ..⟩
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact on_mono o (ih (o x) _) fun r hr => ⟨hr.1, hr.2.1.trans h.1, h.2.trans hr.2.2⟩
theorem on_hash_grows {α : Type} (p : Ask F M α) (z : RState F M) (st : Protocol.State M) :
    On o (fun r => z.slips <+: r.2.1.slips) ((Net.hash (W := W) p).serve (G.eng W) (z, st)) := by
  induction p generalizing z with
  | ret a => exact List.prefix_refl _
  | draw l k ih => exact fun b => ih b z
  | ask x k ih =>
    change On o _ (G.eng W (.inl (.inr x)) (z, st) >>= fun r => (Net.hash (W := W) (k r.1)).serve (G.eng W) r.2)
    rw [eng_call, on_bind, on_map, on_call]
    have h : z.slips <+: (noted z x (o x)).slips := by
      cases x
      · exact named_prefix ..
      all_goals exact List.prefix_refl _
    exact on_mono o (ih (o x) _) fun r hr => h.trans hr
theorem on_hash_plain {α : Type} {p : Ask F M α} (hp : Plain p) (z : RState F M) (st : Protocol.State M) :
    On o (fun r => r.1 = ev o p ∧ Quiet z r.2.1) ((Net.hash (W := W) p).serve (G.eng W) (z, st)) := by
  induction p generalizing z with
  | ret a => exact ⟨rfl, Quiet.refl z⟩
  | draw l k ih => exact hp.elim
  | ask x k ih =>
    change On o _ (G.eng W (.inl (.inr x)) (z, st) >>= fun r => (Net.hash (W := W) (k r.1)).serve (G.eng W) r.2)
    rw [eng_call, on_bind, on_map, on_call]
    have h : Quiet z (noted z x (o x)) := by
      cases x
      · exact Bool.noConfusion hp.1
      all_goals exact ⟨rfl, rfl, rfl⟩
    exact on_mono o (ih (o x) (hp.2 _) _) fun r hr => ⟨hr.1, h.trans hr.2⟩
theorem on_afterDeal_some (base : ℕ) (rq : Request) (sd : Sid) (m : Message F M) (u : RState F M × Protocol.State M) :
    On o (fun r => ∃ ok, r.1 = some (rq, sd, ok)) ((afterDeal (W := W) base rq sd m).serve (G.eng W) u) := by
  unfold afterDeal
  simp only [serve_seq]
  exact on_seq o (on_true o _) fun _ _ => on_seq o (on_true o _) fun _ _ => on_seq o (on_true o _) fun r _ => ⟨r.1, rfl⟩

theorem on_afterDeal_honest (K : Known) {rq : Request} {sd : Sid} {z₀ z : RState F M} {st : Protocol.State M}
    (ok : rq.plan.Ok) (stock : ∀ x ∈ rq.plan.old, InStock G.Fpr G.key z₀ st rq.plan.roles x)
    (hh : ∀ j, ¬ G.c.At rq.plan.roles (roleOf j))
    (hz : z.runs = pair z₀.runs fun j => (G.exOf o 0 rq sd (keptOf z₀ rq.plan)).run j blank false none) (k : Keeps z₀ z)
    (n : Notes (NewBytes z₀ rq) z₀ rq sd z) (given : ¬ G.c.At rq.plan.roles 0 → (rq, sd, (G.deal 0 rq sd).msg o) ∈ z.dealt) :
    On o (fun r => ∃ ok, r.1 = some (rq, sd, ok) ∧ (Unused z₀ sd → ok = true ∧ Done G rq sd z₀ st r.2.1 r.2.2))
      ((afterDeal (W := W) z₀.runs.length rq sd ((G.deal 0 rq sd).msg o)).serve (G.eng W) (z, st)) := by
  by_cases hu : Unused z₀ sd
  swap
  · exact on_mono o (on_afterDeal_some o W _ _ _ _ _) fun r ⟨ok, h⟩ => ⟨ok, h, fun h' => absurd h' hu⟩
  have fit : Fit G (G.exOf o 0 rq sd (keptOf z₀ rq.plan)) z₀.runs := ⟨rfl, exOf_seed .., hh, hu.1⟩
  refine on_parts W o fit (msg_one o K 0 rq sd _) (msg_two o K 0 rq sd _) hz st fun z' k' a b _ s r => ?_
  have r' := r.trans (congrArg (pair z₀.runs) (parted_deal o K (Deal.onPlan_zero _) sd _))
  have q : Quiet z z' := ⟨a, b, s fun hc => by
    have := given hc
    rwa [← msg_restrict o K 0 rq sd] at this⟩
  refine on_mono o (on_relays_honest o W K ok (trueOld_of_stock sd stock) fit r' ((k.trans k').settled ▸ hu.2.1) st) ?_
  rintro x ⟨h1, z₁, k₁, q₁, f⟩
  exact ⟨x.1, rfl, fun _ => ⟨h1, done_of_final o (e := G.exOf o 0 rq sd (keptOf z₀ rq.plan)) stock hu ((k.trans k').trans k₁)
    ((n.quiet q).quiet q₁) f⟩⟩

/-- The schedule with the honest dealer. -/
theorem on_honest (K : Known) (hc : ∀ roles r, ¬ G.c.At roles r) {plan : Plan} {z : RState F M} {st : Protocol.State M}
    (ok : plan.Ok) (stock : ∀ x ∈ plan.old, InStock G.Fpr G.key z st plan.roles x) :
    On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧
        (Unused z sd → ok = true ∧ Done G rq sd z st r.2.1 r.2.2))
      ((schedule (W := W) askDealer plan z.runs.length).serve (G.eng W) (z, st)) := by
  refine G.on_head W o _ st (hc _ _) (hc _ _) (takes_of_stock ok stock 0) (takes_of_stock ok stock 1) ?_
  rintro rq sd rfl rfl
  unfold afterName askDealer
  rw [serve_seq, Net.ask, serve_call, on_bind]
  refine (G.on_deal W o K st (hc _ _) ok (G.deal 0 rq (o (.sid rq))) rfl).2 ?_
  refine on_mono o (on_afterDeal_honest o W K ok stock (fun _ => hc _ _) ?_ ?_ ?_ fun _ => ?_)
    fun r ⟨b, h1, h2⟩ => ⟨rq, _, b, h1, rfl, h2⟩
  · exact (named_runs ..).trans (G.zHead_runs z (G.exOf o 0 rq (o (.sid rq)) (keptOf z rq.plan)) rfl)
  · exact (G.zHead_keeps z rq _ _ _).trans ⟨named_kept .., named_dropped .., named_index .., named_settled ..⟩
  · exact (G.zHead_notes z rq _).named.quiet ⟨rfl, rfl, rfl⟩
  · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The schedule with a corrupt dealer that adds no difference. -/
theorem on_zero (K : Known) {plan : Plan} (hh : ∀ j, ¬ G.c.At plan.roles (roleOf j)) (hc : G.c.At plan.roles 0)
    {z : RState F M} {st : Protocol.State M} (ok : plan.Ok) (stock : ∀ x ∈ plan.old, InStock G.Fpr G.key z st plan.roles x) :
    On o (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧
        (Unused z sd → ok = true ∧ Done G rq sd z st r.2.1 r.2.2))
      ((schedule (W := W) (ownDealer (dealerAdding 0 G.a.2 G.piece G.Fpr G.key)) plan z.runs.length).serve (G.eng W) (z, st)) := by
  refine G.on_head W o _ st (hh 0) (hh 1) (takes_of_stock ok stock 0) (takes_of_stock ok stock 1) ?_
  rintro rq sd rfl -
  unfold afterName ownDealer
  rw [serve_seq, serve_map, adding_eq, on_bind, on_map]
  refine on_mono o (on_and o (on_hash_any o W _ _ st) (on_hash_plain o W (plain_prog _) _ st)) ?_
  rintro ⟨m, z', st'⟩ ⟨⟨h1, h2, h3⟩, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5 ⊢
  subst h1
  rw [h4, Deal.ev_prog]
  refine on_mono o (on_afterDeal_honest o W K ok stock hh ?_ ?_ ?_ fun h => absurd hc h)
    fun r ⟨b, h1, h2⟩ => ⟨rq, _, b, h1, rfl, h2⟩
  · exact h2.trans (G.zHead_runs z (G.exOf o 0 rq sd (keptOf z rq.plan)) rfl)
  · exact (G.zHead_keeps z rq _ _ _).trans h3
  · exact (G.zHead_notes z rq _).quiet h5
end Ctx

theorem delivers (K : Known) : Delivers := by
  intro _ W F M Fpr key p a s piece plan z st ok stock
  refine leaves_aside _ fun o => on_mono o
    (Ctx.on_honest (G := ⟨⟨p, false⟩, a, s, piece, Fpr, key⟩) o W K (fun _ _ => (not_at _ _ _).1) ok stock) ?_
  exact fun r ⟨rq, sd, b, h1, h2, h3⟩ => ⟨rq, sd, b, h1, h2, fun hu => ⟨(h3 hu).1, (h3 hu).2.delivered⟩⟩
theorem unused_init (sd : Sid) : Unused (RState.init F M) sd := by simp [Unused, RState.init]
theorem deliversFirst (K : Known) : DeliversFirst := by
  intro _ W F M Fpr key p a s piece plan ok old
  refine pr_of_leaves W.env (leaves_mono (delivers K W F M Fpr key p a s piece plan (RState.init F M) ⟨[], [], [], []⟩ ok
    (by simp [old])) ?_)
  rintro r ⟨rq, sd, b, h1, h2, h3⟩
  obtain ⟨rfl, h4⟩ := h3 (unused_init sd)
  exact ⟨rq, sd, h1, h2, h4⟩
theorem dealer_at (roles : Roles) : (⟨roles 0, true⟩ : Corruption).At roles 0 := ⟨rfl, roles.symm_apply_apply 0⟩
theorem dealer_alone (roles : Roles) (j : Signer) : ¬ (⟨roles 0, true⟩ : Corruption).At roles (roleOf j) :=
  fun h => (Fin.succ_ne_zero j) (h.2.symm.trans (roles.symm_apply_apply 0))
theorem zeroDelivers (K : Known) : ZeroDelivers := by
  refine ⟨fun F M A rq s sA sB kA kB => dealerWith_zero K A rq s sA sB kA kB, ?_⟩
  intro _ W F M Fpr key a s piece plan z st ok stock
  refine leaves_aside _ fun o => on_mono o
    (Ctx.on_zero (G := ⟨⟨plan.roles 0, true⟩, a, s, piece, Fpr, key⟩) o W K (dealer_alone _) (dealer_at _) ok stock) ?_
  exact fun r ⟨rq, sd, b, h1, h2, h3⟩ => ⟨rq, sd, b, h1, h2, fun hu => ⟨(h3 hu).1, (h3 hu).2.delivered⟩⟩
end Nunatak.Engine.Delivery
