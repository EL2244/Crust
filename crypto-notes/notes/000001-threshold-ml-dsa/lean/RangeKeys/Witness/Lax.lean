import RangeKeys.Witness.LaxAttack
import RangeKeys.Proof.OneMessage
/-! # A vouch with no hold gives the adversary a key of its own -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Progress Classical Finset Function
variable {G : Setting} {g : Oracles G} {a : Rho × Mat} {κ : Fin G.U} {α : Type}

def NoVouch : Ask G → Prop | .vouch .. => False | _ => True
theorem lax_same (l x s) (h : NoVouch x) : laxHost a (.ask κ l x) s = host a (.ask κ l x) s := by
  cases x <;> first | rfl | exact h.elim
/-- The honest parties of `T` in turn pass from `p` to `p'`. -/
theorem sweepOn (T : Finset (Party G)) (hT : ∀ l ∈ T, l ∉ G.C) {p p' : Process G} (x : (x : Ask G) × x.Value)
    (step : ∀ l s, l ∉ G.C → s.proc κ l = p → (∀ j ∉ G.C, s.proc κ j = p ∨ s.proc κ j = p') →
      fixed (ans g a.2) (act s κ l a x.1) = .pure (some x.2, s.put κ l p'))
    {s : State G} (hs : ∀ l ∉ G.C, s.proc κ l = p) :
    ∃ s', Runs g a κ (T.toList.map fun l => ⟨l, x⟩) s s' ∧ ∀ l ∉ G.C, s'.proc κ l = if l ∈ T then p' else p := by
  obtain ⟨s', r, h⟩ := phase (g := g) (a := a) (κ := κ) (fun l => ⟨l, x⟩)
    (fun done s => ∀ l ∉ G.C, s.proc κ l = if done l then p' else p) T.toList (nodup_toList _)
    (fun done l s hl hd h1 => by
      have hl := hT l (mem_toList.1 hl)
      refine ⟨_, ⟨hl, step l s hl (by rw [h1 l hl, if_neg hd]) fun j hj => by rw [h1 j hj]; split <;> simp⟩, fun j hj => ?_⟩
      rw [put_proc, h1 j hj]; by_cases e : j = l <;> simp [e])
    (fun _ => False) (fun _ _ => id) s fun l hl => by simpa using hs l hl
  exact ⟨s', r, fun l hl => by rw [h l hl]; simp⟩

variable {d₀ : Deal G} {K S : Fin G.D ↪ Party G} {i₀ : Fin G.D} {σ₀ : G.Γ.Sig}
def NoRequest : Move G → Prop | .ask _ _ (.request ..) => False | _ => True
theorem lax_req (x : Move G) (h : NoRequest x) (s : State G) : Leaves (fun r => Digests.SameReq s r.2) (laxHost a x s) := by
  have same : Digests.SameReq s s := fun _ _ => rfl
  cases x with
  | hash | commit => exact fun _ => same
  | sign i m =>
    simp only [laxHost, host]; split
    · exact fun _ => same
    · exact same
  | ask κ l x =>
    simp only [laxHost]; split
    · exact same
    · refine leaves_via ?_ _
      by_cases v : NoVouch x
      · rw [show laxAct s κ l a x = act s κ l a x by cases x <;> first | rfl | exact v.elim]
        exact Digests.act_req s κ l a (by rintro _ _ _ rfl; exact h)
      · cases x <;> first | exact (v trivial).elim | skip
        simp only [laxAct]; split
        · split
          · refine leaves_any _ fun o => ?_
            cases o with
            | none => exact same
            | some pad => exact Digests.put_req (s := s) rfl
          · exact same
        · exact same
theorem serve_req {p : Player G α} (h : Only NoRequest p) (s : State G) :
    Leaves (fun r => Digests.SameReq s r.2) (p.serve (laxHost a) s) := by
  induction p generalizing s with
  | ret x => exact fun _ _ => rfl
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih =>
    exact RangeKeys.leaves_bind (lax_req x h.1 s) fun r e => leaves_mono (ih r.1 (h.2 _) r.2) fun _ e' κ l => (e' κ l).trans (e κ l)
theorem turns_plain (d : Deal G) : ∀ t ∈ turns K i₀ d, NoVouch t.2.1 ∧ NoRequest (.ask κ t.1 t.2.1) := by
  intro t ht
  simp only [turns, List.mem_append, List.mem_map] at ht
  rcases ht with (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩
  · unfold Progress.taking; split <;> exact ⟨trivial, trivial⟩
  all_goals exact ⟨trivial, trivial⟩
theorem only_asks {ts : List (Turn G)} (h : ∀ t ∈ ts, NoRequest (.ask κ t.1 t.2.1)) : Only NoRequest (asks κ ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h t List.mem_cons_self, fun _ => ih fun t ht => h t (List.mem_cons_of_mem _ ht)⟩
theorem attack_only (i) : Only NoRequest (laxAttack κ d₀ K S i₀ σ₀ i) :=
  only_seq (only_call trivial) fun _ => only_seq (only_each fun _ => only_call trivial) fun _ =>
    only_seq (only_asks fun t ht => (turns_plain _ t ht).2) fun _ => only_seq (only_each fun _ => only_call trivial) fun _ =>
    only_seq (only_call trivial) fun _ => only_seq (only_call trivial) fun _ => only_seq (only_call trivial) fun _ =>
    only_seq (only_each fun _ => only_call trivial) fun _ =>
    only_seq (only_seq (only_call trivial) fun _ => only_seq (only_call trivial) fun _ => trivial) fun _ =>
    only_seq (only_call trivial) fun _ => trivial
theorem of_zero (a : Rho × Mat) : PK.of a 0 = ⟨a.1, a.2, 0⟩ := by
  have : high (0 : Vec 6 Fq) = 0 := funext fun i => by simp only [high_form, Pi.zero_apply]; decide
  rw [PK.of, this]
variable {E : Fin G.f ↪ Party G} {w : ℕ}
theorem act_vouched (s : State G) (l) {x : Ask G} (h : NoVouch x) (h' : NoRequest (.ask κ l x)) (h'' : ∀ v ops, x ≠ .answer v ops) :
    Leaves (·.2.vouched = s.vouched) (act s κ l a x) := by
  cases x with
  | deal => simp only [act]; split; exacts [rfl, leaves_any _ fun _ => leaves_any _ fun _ => rfl]
  | take i => simp only [act]; split; exacts [leaves_any _ fun _ => rfl, rfl]
  | give | echoDeal | echoPlan => simp only [act]; show _ = _; split <;> rfl
  | spares | openKey | «open» =>
    simp only [act]; split
    · split; exacts [leaves_any _ fun _ => rfl, rfl]
    · rfl
  | vouch => exact h.elim
  | request => exact h'.elim
  | answer v ops => exact absurd rfl (h'' v ops)
theorem runs_vouched {ts s s'} (r : Runs g a κ ts s s')
    (h : ∀ t ∈ ts, NoVouch t.2.1 ∧ NoRequest (.ask κ t.1 t.2.1) ∧ ∀ v ops, t.2.1 ≠ .answer v ops) : s'.vouched = s.vouched := by
  induction r with
  | nil s => rfl
  | @cons l x y rest s s₁ s₂ hl h1 _ ih =>
    obtain ⟨n1, n2, n3⟩ := h _ List.mem_cons_self
    exact (ih fun t ht => h t (List.mem_cons_of_mem _ ht)).trans (RangeKeys.fixed_leaves g
      (leaves_via (act_vouched s l n1 n2 n3) _) (some y, s₁) (h1 ▸ (PMF.mem_support_pure_iff _ _).2 rfl))
theorem turns_no_answer (d : Deal G) : ∀ t ∈ turns K i₀ d, ∀ v ops, t.2.1 ≠ .answer v ops := by
  intro t ht
  simp only [turns, List.mem_append, List.mem_map] at ht
  rcases ht with (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩
  · unfold Progress.taking; split <;> exact fun _ _ => nofun
  all_goals exact fun _ _ => nofun
/-- The run up to the request for the vouch, under either host. -/
theorem attack_front {H : Host G} {sk} (same : ∀ l x s, NoVouch x → H (.ask κ l x) s = host a (.ask κ l x) s)
    (sameG : ∀ e op s, H (.commit e op) s = host a (.commit e op) s) (hG : G.Fit E w) (hf : 1 ≤ G.f) (hd : d₀.Ok)
    (hK : ∀ n, K n ∉ G.C ↔ n = i₀) (hS : ∀ n, S n ∈ G.Cᶜ.erase (K i₀)) (hC : #G.C = G.f) (pub) :
    ∃ (op : Op) (s : State G) (π : Plan G) (pad : Cover G),
      sem H sk g a.2 (laxAttack κ d₀ K S i₀ σ₀ (a, pub)) .empty = sem H sk g a.2 (laxEnd κ K i₀ σ₀ a op) s ∧
      (s.proc κ (K i₀)).plan = some π ∧ (s.proc κ (K i₀)).t = none ∧ π.sum = pad.1 ∧ s.vouched = [] ∧
      fixed (ans g a.2) (pads κ π none fun n => if n = i₀ then op else 0) = .pure (some pad) ∧
      ∀ j ∉ G.C, j ≠ K i₀ → (s.proc κ j).plan ≠ some π := by
  have semG (e op s) : sem H sk g a.2 (askG e op) s = .pure (commitAt g e op, s) := by
    rw [sem, askG, serve_call, sameG]; rfl
  have hV : K i₀ ∉ G.C := (hK i₀).2 rfl
  let own (j : Party G) : Dig × Cover G := commitAt g (κ, j, d₀.key j) 0
  let d := laxDeal d₀ K own fun b => (sealedAt g a.2 (κ, K i₀, b)).1
  let s₁ : State G := { (State.empty : State G) with dealt := (update (State.empty : State G).dealt κ
    (update ((State.empty : State G).dealt κ) (K i₀) True)) }
  have e1 : sem H sk g a.2 (ask κ (K i₀) .deal) .empty = .pure (some (dealtAt g a κ (K i₀)), s₁) := by
    refine (sem_step (p := act _ κ (K i₀) a _) ((same _ _ _ (by trivial)).trans (if_neg hV))).trans ?_
    simp only [act]
    rw [if_neg (by simp [State.empty])]
    exact (fixed_then (fixed_each (v := fun b => sealedAt g a.2 (κ, K i₀, b)) fun _ => rfl) _).trans
      (fixed_then (fixed_each (v := fun b => (coinsAt g (κ, K i₀, b)).share) fun _ => rfl) _)
  have ok : d.Ok := ⟨by simp [d, laxDeal], hd.2⟩
  have okπ : (laxPlan K d 0).Ok := ⟨fun n => mem_map_of_mem _ (mem_univ n), fun n => ⟨n, rfl⟩⟩
  have okπ' (sum) : (latePlan K d sum).Ok :=
    ⟨fun n => mem_map_of_mem _ (mem_univ _), fun n => ⟨Fin.rev n, congrArg K (Fin.rev_rev n)⟩⟩
  have only (j) (hj : j ∈ d.counted) (c : j ∉ G.C) : j = K i₀ := by
    obtain ⟨n, -, rfl⟩ := mem_map.1 hj; rw [(hK n).1 c]
  let p1 := took d (· ∈ d.counted)
  let p2 : Process G := { p1 with deal := some d }
  let p3 (π : Plan G) : Process G := { p2 with plan := some π }
  obtain ⟨s₂, r₂, a₂, -⟩ := give_phase (g := g) (a := a) (κ := κ) d
    (fun j hj c b => by obtain rfl := only j hj c; exact congrFun (if_neg c) b) (s := s₁)
    (fun l => by simp [s₁, State.empty, Witness.taking]) fun j hj c => by obtain rfl := only j hj c; simp [s₁]
  obtain ⟨s₃, r₃, a₃⟩ := sweepOn (g := g) (a := a) (p' := p2) G.Cᶜ (fun _ => mem_compl.1) ⟨.echoDeal d, ()⟩ (fun l s hl h _ => by
    simp only [act, h]
    rw [if_pos ⟨rfl, ok, fun i hi => if_pos hi⟩]; rfl) a₂
  have step (π : Plan G) (e : π.deal = d) (okp : π.Ok) (l) (s : State G) (h : s.proc κ l = p2)
      (all : ∀ j ∉ G.C, (s.proc κ j).deal = some d) :
      fixed (ans g a.2) (act s κ l a (.echoPlan π)) = .pure (some (), s.put κ l (p3 π)) := by
    simp only [act]
    rw [if_pos ⟨by rw [h]; rfl, ⟨by rw [h, e], by rw [e]; exact quorum_all all⟩, okp⟩, h]; rfl
  obtain ⟨s₄, r₄, a₄⟩ := sweepOn (g := g) (a := a) (p := p2) (p' := p3 (laxPlan K d 0)) (G.Cᶜ.erase (K i₀))
    (fun _ h => mem_compl.1 (mem_of_mem_erase h)) ⟨.echoPlan (laxPlan K d 0), ()⟩
    (fun l s _ h all => step _ rfl okπ l s h fun j hj => by rcases all j hj with e | e <;> rw [e]) fun l hl => by
      rw [a₃ l hl, if_pos (mem_compl.2 hl)]
  have held (n) : s₄.HoldsPlan κ (S n) (laxPlan K d 0) := by
    have each (j) (hj : j ∈ G.Cᶜ.erase (K i₀)) : (s₄.proc κ j).plan = some (laxPlan K d 0) := by
      rw [a₄ j (mem_compl.1 (mem_of_mem_erase hj)), if_pos hj]
    refine ⟨each _ (hS n), le_trans ?_ (Nat.add_le_add_right (card_le_card (s := G.Cᶜ.erase (K i₀)) fun j hj => by
      simpa using ⟨mem_compl.1 (mem_of_mem_erase hj), each j hj⟩) _)⟩
    rw [card_erase_of_mem (mem_compl.2 hV), card_compl, Fintype.card_fin]; have := hG.three; omega
  have e3 (n) : sem H sk g a.2 (ask κ (S n) .openKey) s₄ =
      .pure (some fun i => (shareAt g κ (S n) (laxPlan K d 0) none i).1, s₄) := by
    refine (sem_step (p := act _ κ (S n) a _) ((same _ _ _ (by trivial)).trans (if_neg (mem_compl.1 (mem_of_mem_erase (hS n)))))).trans ?_
    simp only [act, (held n).1]
    rw [if_pos (held n)]; rfl
  let c := coinsAt g (κ, K i₀, d₀.key (K i₀))
  have eop : (atZero S fun l => if h : ∃ n, S n = l then
      (some fun i => (shareAt g κ (S h.choose) (laxPlan K d 0) none i).1).getD 0 i₀ else 0) = c.op := by
    rw [← atZero_op S hG.size.2 c]
    refine atZero_congr S fun n => ?_
    have h : ∃ m, S m = S n := ⟨n, rfl⟩
    rw [dif_pos h, h.choose_spec, Option.getD_some, shareAt, if_neg (show ((laxPlan K d 0).place none i₀).1 ∉ G.C from hV)]; rfl
  let pad := commitAt g (κ, K i₀, d₀.key (K i₀)) c.op
  let sum := (∑ n, if n = i₀ then pad.2 else (own (K n)).2).1
  have at₄ : s₄.proc κ (K i₀) = p2 := by rw [a₄ _ hV, if_neg (notMem_erase _ _)]
  have e4 : sem H sk g a.2 (ask κ (K i₀) (.echoPlan (latePlan K d sum))) s₄ =
      .pure (some (), s₄.put κ (K i₀) (p3 (latePlan K d sum))) :=
    (sem_step (p := act _ κ (K i₀) a _) ((same _ _ _ (by trivial)).trans (if_neg hV))).trans
      (step _ rfl (okπ' sum) _ s₄ at₄ fun j hj => by rw [a₄ j hj]; split <;> rfl)
  have tests : fixed (ans g a.2) (pads κ (latePlan K d sum) none fun n => if n = i₀ then c.op else 0) =
      .pure (some (∑ n, if n = i₀ then pad.2 else (own (K n)).2)) := by
    refine (fixed_then (fixed_each (v := fun n => some (if n = i₀ then pad else own (K n))) fun n => ?_) _).trans ?_
    · show PMF.pure (some (commitAt g (κ, K n, d₀.key (K n)) (if n = i₀ then c.op else 0))) = _
      by_cases e : n = i₀
      · subst e; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg e, if_neg e]
    · rw [if_pos fun n => ?_]
      · exact congrArg (fun x => PMF.pure (some x)) (sum_congr rfl fun n _ => apply_ite Prod.snd ..)
      · show some (if n = i₀ then pad else own (K n)).1 = some ((if K n ∈ G.C then fun _ => (own (K n)).1 else fun b => (sealedAt g a.2 (κ, K i₀, b)).1) (d₀.key (K n)))
        by_cases e : n = i₀
        · subst e; rw [if_pos rfl, if_neg hV]; rfl
        · rw [if_neg e, if_pos (not_not.1 (mt (hK n).1 e))]
  have e2 : sem H sk g a.2 (asks κ (turns K i₀ d)) s₁ = .pure ((), s₄) :=
    sem_asks same ((r₂.append r₃).append r₄) fun t ht => (turns_plain (κ := κ) d t ht).1
  refine ⟨c.op, s₄.put κ (K i₀) (p3 (latePlan K d sum)), latePlan K d sum, _, ?_, by rw [put_same], by rw [put_same]; rfl, rfl,
    runs_vouched ((r₂.append r₃).append r₄) fun t ht =>
      ⟨(turns_plain (κ := κ) d t ht).1, (turns_plain (κ := κ) d t ht).2, turns_no_answer d t ht⟩, tests, fun j hj ne e => ?_⟩
  · rw [laxAttack, sem_then e1, sem_then (sem_each (v := own) fun _ => semG ..)]
    refine (sem_then e2 _).trans ?_
    rw [sem_then (sem_each e3)]
    dsimp only
    rw [eop, sem_then (semG ..)]
    exact sem_then e4 _
  · rw [put_proc, if_neg fun z => ne z.2, a₄ j hj, if_pos (mem_erase.2 ⟨ne, mem_compl.2 hj⟩)] at e
    have e := Option.some.inj e
    simp only [laxPlan, latePlan, Plan.mk.injEq, heq_eq_eq, true_and, eq_self] at e
    have := congrArg Fin.val (K.injective (DFunLike.congr_fun e.1 0))
    simp only [Fin.val_zero] at this
    change 0 = G.f + 1 - (0 + 1) at this
    omega
theorem attack_run (hG : G.Fit E w) (hf : 1 ≤ G.f) (hd : d₀.Ok) (hK : ∀ n, K n ∉ G.C ↔ n = i₀)
    (hS : ∀ n, S n ∈ G.Cᶜ.erase (K i₀)) (hC : #G.C = G.f) (well : SignsWell g) {k : Pairs G}
    (hk : ∀ i, k i ∈ (fixed g (G.Γ.keygen.via hash)).support) (pub) :
    ∀ r ∈ (sem (laxHost a) (fun i => (k i).2) g a.2 (laxAttack κ d₀ K S i₀ σ₀ (a, pub)) .empty).support,
      ∃ σ, Gives g ((G.Γ.verify (k (K i₀)).1 (G.str (PK.of a 0) []) σ).via hash) True ∧
        r.1 = ⟨PK.of a 0, [], K, fun _ => σ, [], [⟨take 48 (g (.h (take 64 (g (.h (take 64 (g (.h (PK.of a 0).encode)) ++ [])))
          ++ w1Encode 0))), 0, 0⟩]⟩ := by
  have hV : K i₀ ∉ G.C := (hK i₀).2 rfl
  obtain ⟨op, s, π, pad, e, e1, e2, e3, -, tests, -⟩ := attack_front (g := g) (κ := κ) (σ₀ := σ₀) (H := laxHost a)
    (sk := fun i => (k i).2) lax_same (fun _ _ _ => rfl) hG hf hd hK hS hC pub
  obtain ⟨s₆, e5, may⟩ : ∃ s₆, sem (laxHost a) (fun i => (k i).2) g a.2
      (ask κ (K i₀) (.vouch (fun n => if n = i₀ then op else 0) [])) s = .pure (some (), s₆) ∧
      s₆.MaySign (K i₀) (G.str (PK.of a 0) []) := by
    refine ⟨{ s.put κ (K i₀) { s.proc κ (K i₀) with t := some 0 } with vouched := (K i₀, G.str (PK.of a 0) []) :: s.vouched },
      (sem_step (if_neg hV)).trans ?_, hV, .inl List.mem_cons_self⟩
    simp only [laxAct, e1]
    rw [if_pos e2]
    refine (fixed_then tests _).trans ?_
    simp only [Option.elim, e3, sub_self]
    rfl
  intro r hr
  rw [e, laxEnd, sem_then e5, sem_bind] at hr
  obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨-, e6⟩ := sem_signs well hk (fun _ _ _ => rfl) (fun _ : Fin 1 => K i₀) _ (fun _ => may) x hx
  obtain ⟨σ, e7, e8⟩ := e6 0
  refine ⟨σ, e8, ?_⟩
  rw [(PMF.mem_support_pure_iff _ _).1 hr, e7]; rfl
/-- With the hold, the vouch and its signature are refused. -/
theorem guarded_run (hG : G.Fit E w) (hf : 1 ≤ G.f) (hd : d₀.Ok) (hK : ∀ n, K n ∉ G.C ↔ n = i₀)
    (hS : ∀ n, S n ∈ G.Cᶜ.erase (K i₀)) (hC : #G.C = G.f) (sk pub) :
    ∀ r ∈ (sem (host a) sk g a.2 (laxAttack κ d₀ K S i₀ σ₀ (a, pub)) .empty).support,
      r.1.who = K ∧ r.1.vouches = fun _ => σ₀ := by
  have hV : K i₀ ∉ G.C := (hK i₀).2 rfl
  obtain ⟨op, s, π, pad, e, e1, -, -, e4, -, alone⟩ := attack_front (g := g) (κ := κ) (σ₀ := σ₀) (H := host a)
    (sk := sk) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hG hf hd hK hS hC pub
  have unheld : ¬ s.HoldsPlan κ (K i₀) π := fun h => by
    have h1 : #{j | j ∉ G.C ∧ (s.proc κ j).plan = some π} ≤ #({K i₀} : Finset (Party G)) := card_le_card fun j hj => by
      obtain ⟨-, c, p⟩ := mem_filter.1 hj
      exact mem_singleton.2 (by_contra fun ne => alone j c ne p)
    have h2 : G.N - G.f ≤ #{j | j ∉ G.C ∧ (s.proc κ j).plan = some π} + #G.C := by
      have := h.2; unfold Quorum at this; convert this
    rw [card_singleton] at h1; have := hG.three; omega
  have e5 : sem (host a) sk g a.2 (ask κ (K i₀) (.vouch (fun n => if n = i₀ then op else 0) [])) s = .pure (none, s) := by
    refine (sem_step (p := act _ κ (K i₀) a _) (if_neg hV)).trans ?_
    simp only [act, e1]
    rw [if_neg fun h => unheld h.1]; rfl
  have e6 : sem (host a) sk g a.2 (call (Move.sign (K i₀) (G.str (PK.of a 0) []))) s = .pure (none, s) := by
    rw [sem, serve_call, host, if_neg fun h => h.2.elim (by rw [e4]; exact List.not_mem_nil) fun h => h _ _ rfl]; rfl
  intro r hr
  rw [e, laxEnd, sem_then e5, sem_then (sem_each (v := fun _ => none) fun _ => e6)] at hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, rfl⟩
theorem placed (hG : G.Fit E w) (hf : 1 ≤ G.f) (hC : #G.C = G.f) (hd : d₀.Ok) : ∃ K S i₀, Placed d₀ K S i₀ := by
  have h2 := many_honest hG
  obtain ⟨V, hV⟩ : G.Cᶜ.Nonempty := card_pos.1 (by omega)
  have hc : #(insert V G.C) = G.D := by rw [card_insert_of_notMem (mem_compl.1 hV), hC]
  let K : Fin G.D ↪ Party G := ((insert V G.C).orderEmbOfFin hc).toEmbedding
  obtain ⟨i₀, hi⟩ : V ∈ Set.range K := by
    show V ∈ Set.range ((insert V G.C).orderEmbOfFin hc); rw [range_orderEmbOfFin]; exact mem_insert_self ..
  have hK (n) : K n ∉ G.C ↔ n = i₀ := ⟨fun c => K.injective
    (((mem_insert.1 (orderEmbOfFin_mem _ hc n)).resolve_right c).trans hi.symm), fun e => e ▸ hi ▸ mem_compl.1 hV⟩
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := G.Cᶜ.erase (K i₀)) (n := G.D)
    (by rw [hi, card_erase_of_mem hV]; unfold Setting.D; omega)
  exact ⟨K, (T.orderEmbOfFin ht).toEmbedding, i₀, hd, hK, fun n => hT (orderEmbOfFin_mem _ ht n)⟩
theorem lax_wins (hG : G.Fit E w) (hf : 1 ≤ G.f) (hC : #G.C = G.f) (hP : Placed d₀ K S i₀) (well : ∀ g : Oracles G, SignsWell g) :
    lazy Point.law (Ending.Forged <$> laxGame (laxAttack κ d₀ K S i₀ σ₀)) (fun _ => none) True = 1 := by
  obtain ⟨hd, hK, hS⟩ := hP
  let 𝒜 := laxAttack κ d₀ K S i₀ σ₀
  have key (g : Oracles G) : At g Ending.Forged (laxGame 𝒜) := by
    refine At.any _ fun a => At.bind (P := fun k : Pairs G => ∀ i, k i ∈ (fixed g (G.Γ.keygen.via hash)).support)
      (fun k hk i => keys_support hk i) fun k hk x hx => ?_
    rw [Witness.fixed_bind] at hx
    obtain ⟨r, hr, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨σ, e1, e2⟩ := attack_run hG hf hd hK hS hC (well g) hk _ r hr
    have no := RangeKeys.fixed_leaves g (leaves_via (serve_req (attack_only _) .empty) _) r hr
    rw [Witness.fixed_bind] at hx
    obtain ⟨ok, hok, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    rw [(PMF.mem_support_pure_iff _ _).1 hx]
    rw [e2] at hok
    refine ⟨passes_one rfl rfl (fun n c => by obtain rfl := (hK n).1 c; exact e1) ?_ ok hok, ?_⟩
    · refine (fixed_via g (h := hash) (u := fun x => g (.h x)) (fun _ => rfl) (accepts call 55 _ _ _)).trans
        ((Nilas.fixed_accepts ..).trans (congrArg PMF.pure (eq_true ⟨⟨?_, ?_⟩, by simp [weight]⟩)))
      · rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
      · rw [of_zero]; exact congrArg (fun w => take 48 (g (.h (_ ++ w1Encode w)))) ((w1At_zero a _ _).symm.trans (w1At_eq ..))
    · have : r.2.heldOn a r.1.pk r.1.msg = ∅ := by
        rw [State.heldOn, filter_eq_empty_iff]; rintro y - ⟨l, π, q, t, h, -⟩
        have := h.2.1; rw [no] at this; cases this
      show #(r.2.heldOn a r.1.pk r.1.msg) < r.1.sigs.length
      rw [this, e2]; exact Nat.one_pos
  have h1 : ∀ x ∈ (lazy Point.law (Ending.Forged <$> laxGame 𝒜) fun _ => none).support, x = True := fun x hx => by
    obtain ⟨g, -, h2⟩ := exists_fixed _ _ _ hx
    exact At.bind (P' := (· = True)) (key g) (fun e he => At.pure (eq_true he)) x h2
  refine (PMF.apply_eq_one_iff _ _).2 (Set.Subset.antisymm (fun x hx => h1 x hx) fun x hx => ?_)
  obtain ⟨y, hy⟩ := PMF.support_nonempty (lazy Point.law (Ending.Forged <$> laxGame 𝒜) fun _ => none)
  rw [Set.mem_singleton_iff.1 hx, ← h1 y hy]; exact hy
theorem laxVouch : LaxVouch := by
  intro G E w hG hf hC hU ⟨d₀, hd⟩ well
  obtain ⟨K, S, i₀, hP⟩ := placed hG hf hC hd
  obtain ⟨σ₀⟩ := sig_nonempty (well fun z => z.law.support_nonempty.some)
  exact ⟨laxAttack ⟨0, hU⟩ d₀ K S i₀ σ₀, lax_wins hG hf hC hP well⟩
theorem guarded_loses (hG : G.Fit E w) (hf : 1 ≤ G.f) (hC : #G.C = G.f) (hP : Placed d₀ K S i₀)
    (bad : ∀ (g : Oracles G) k m, Gives g ((G.Γ.verify k m σ₀).via hash) False) :
    chance (laxAttack κ d₀ K S i₀ σ₀) Ending.Forged = 0 := by
  obtain ⟨hd, hK, hS⟩ := hP
  have key (g : Oracles G) : At g (¬ ·.ok) (game (laxAttack κ d₀ K S i₀ σ₀)) := by
    refine At.any _ fun a => At.any _ fun k x hx => ?_
    rw [Witness.fixed_bind] at hx
    obtain ⟨r, hr, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    obtain ⟨e1, e2⟩ := guarded_run hG hf hd hK hS hC _ _ r hr
    rw [Witness.fixed_bind] at hx
    obtain ⟨ok, hok, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    rw [(PMF.mem_support_pure_iff _ _).1 hx]
    simp only [passes, Common.via_bind, via_each, Witness.fixed_bind] at hok
    obtain ⟨v, hv, hok⟩ := (PMF.mem_support_bind_iff ..).1 hok
    obtain ⟨u, -, hok⟩ := (PMF.mem_support_bind_iff ..).1 hok
    rw [(PMF.mem_support_pure_iff _ _).1 hok]
    rw [fixed_each (v := fun _ => False) fun i => by rw [e2]; exact bad g _ _] at hv
    rw [(PMF.mem_support_pure_iff _ _).1 hv]
    exact fun h => h.1 i₀ (e1 ▸ (hK i₀).2 rfl)
  have zero : lazy Point.law (Ending.Forged <$> game (laxAttack κ d₀ K S i₀ σ₀)) (fun _ => none) True = 0 := by
    by_contra ne
    obtain ⟨g, -, h⟩ := exists_fixed _ _ _ ((PMF.mem_support_iff _ _).2 ne)
    exact At.bind (P' := (¬ ·)) (key g) (fun e he => At.pure fun f => he f.1) True h trivial
  rw [chance, zero]; rfl
theorem asks_calls (ts : List (Turn G)) : (asks κ ts).Calls Move.isHash 0 := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨le_rfl, fun _ => ih⟩
theorem attack_calls (i) : (laxAttack κ d₀ K S i₀ σ₀ i).Calls Move.isHash (G.N + 4) := by
  have no (x : Move G) (h : x.isHash = false) : (call x : Player G _).Calls Move.isHash 0 := Prog.Calls.call_zero h 0
  have one (x : Move G) : (call x : Player G _).Calls Move.isHash 1 := Prog.Calls.call_one x
  refine Prog.Calls.bind_le (b := G.N + 4) (no _ rfl) (fun r => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 4) (Prog.Calls.each (a := 1) fun _ => one _) (fun own => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 4) (asks_calls _) (fun _ => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 4) (Prog.Calls.each (a := 0) fun _ => no _ rfl) (fun o => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 3) (one _) (fun pad => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 3) (no _ rfl) (fun _ => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 3) (no _ rfl) (fun _ => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 3) (Prog.Calls.each (a := 0) fun _ => no _ rfl) (fun _ => ?_) (by omega)
  refine Prog.Calls.bind_le (b := 1) (Prog.Calls.digest (k := 1) (fun x => one (.hash x)) _ _) (fun _ => ?_) (by omega)
  exact Prog.Calls.bind_le (b := 0) (one _) (fun _ => trivial) (by omega)
theorem guardNeeded : GuardNeeded := fun _ _ _ hG hf hC _ _ hd =>
  ⟨placed hG hf hC hd, fun _ _ _ _ hP => ⟨attack_calls, lax_wins hG hf hC hP, guarded_loses hG hf hC hP⟩⟩
theorem someSign : SomeSign := ⟨⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩, by
  rintro ⟨N, U, L, B, Λ, ks, ny, b, R, C, sh, no, Γ, str⟩ rfl g k _ m o ho
  exact ⟨(), (PMF.mem_support_pure_iff _ _).1 ho, rfl⟩⟩
end RangeKeys.Witness
