import MoulinCores.Proof.Engine.Early.KeepsPlain

/-! # Early calls for weights: the client beside the translator's copy wins no more often than the translator in the game with pledges -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Core Common.Prog Normal
open scoped ENNReal
namespace Soon
variable [D : Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (μ : Vec 5 Short → PMF Pair) (N : Counts) (X : F.Rules C C')
  (key : Key) {α : Type}

/-! ## The game with pledges -/
def pledgeCode : (x : ((Bytes ⊕ Wire.Move F.rings) ⊕ Name × Pledge p) ⊕ (F.setting C C').Hash) → Wire.State (R := F.rings) × (Name → Option (Pledge p)) →
    O F C C' (Two (Two (Two (fun _ => Out) Wire.Move.Reply) fun _ => Unit) (Hash.Ans _) x × Wire.State (R := F.rings) × (Name → Option (Pledge p)))
  | .inl x, s => (pledged μ C C'.1 N key x s).via fun | .inl z => hashed z | .inr z => look z
  | .inr z, s => (·, s) <$> port (call z)
theorem pledge_abs (x : F.Pledging C C' α) (w a b c) :
    (lawWith (under (under (under (ro fun _ => unif Out) (keeps Table.law)) (pledged μ C C'.1 N key)) (keeps (Setting.Hash.law _))) x
      (a, w, c, b)).map (fun r => (r.1, r.2.2.1, J r.2.1 r.2.2.2.2 r.2.2.2.1)) = lawWith (under (ro ν) (pledgeCode μ N key)) x (w, J a b c) := by
  refine lawWith_abs (fun s : _ × _ × _ × _ => (s.2.1, J s.1 s.2.2.2 s.2.2.1)) (fun z s => ?_) x (a, w, c, b)
  obtain ⟨a, v, c, b⟩ := s
  rcases z with z | z
  · rw [keeps_inl, under]
    conv_rhs => rw [under, pledgeCode]; erw [onWith]
    simp only [PMF.map_comp]; rfl
  · rw [keeps_inr]
    simp only [under, pledgeCode, lawWith_map, portG, lawWith_call, PMF.map_comp]; rfl
variable (F C C') in
abbrev Real' := (F.Copy C C' × Steps p) × Wire.State (R := F.rings) × (Name → Option (Pledge p))
def codeR (c : F.RunCall C C') (u : Real' F C C') : O F C C' (c.Reply × Real' F C C') :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (translateCall N X c u.1).serve (pledgeCode μ N key) u.2
/-- The last test. -/
def last (pk : PK) (a : Bytes × Sig) (T : Tab (ZV F C C')) (P : Prop) : ℝ≥0∞ :=
  mean (lawWith (ro ν) ((accepts call 55 pk a.1 a.2).via hashed) T) fun y => ind (y.1 ∧ P)
theorem right_eq (P : Opened → F.RunEager C C' (Bytes × Sig)) : Pr (gamePledged μ C C'.1 N fun w => translateEarly N X (P w)) =
    (mean ((ideal Stock.key).bind fun key => (opened key.2.1).map (key, ·)) fun kw =>
      mean (lawWith (under (ro ν) (codeR μ N X kw.1)) (P kw.2) ((((firstRight : Over.Right F C C').1, 0), ({}, {}, 0), fun _ => none), fun _ => none)) fun r =>
        last kw.1.pub.pk r.1 r.2.2 (r.2.1.2.1.1.book.key ≠ none ∧ r.1.1 ∉ r.2.1.2.1.1.book.signed)).toReal := by
  rw [Common.Pr, law_eq_lazy, ← mean_ind_true, Blur.lazy_ro, mean_map, gamePledged, mean_lawWith_sample_seq, mean_bind]
  refine congrArg _ (congrArg _ (funext fun key => ?_))
  rw [mean_lawWith_sample_seq, mean_map]
  refine congrArg _ (funext fun w => ?_)
  rw [mean_lawWith_seq, mean_aside, mean_lawWith_serve, Frame.translateEarly, mean_lawWith_map, mean_aside]
  let φ (r : ((Bytes × Sig) × F.Copy C C' × Steps p) × (Wire.State (R := F.rings) × (Name → Option (Pledge p))) × Tab (ZV F C C')) : ℝ≥0∞ :=
    last key.pub.pk r.1.1 r.2.2 (r.2.1.1.1.book.key ≠ none ∧ r.1.1.1 ∉ r.2.1.1.1.book.signed)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (pledge_abs μ N key _ _ _ _ _))).trans ?_)
  · obtain ⟨⟨⟨msg, σ'⟩, s⟩, a, ⟨⟨W, V⟩, Y⟩, c, b⟩ := r
    simp only [φ, last, onH, mean_map, mean_lawWith_seq, mean_lawWith_pure]
  rw [J_none]
  refine (mean_lawWith_serve (ro ν) (pledgeCode μ N key) _ _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  rw [serve_serve_pair, mean_lawWith_map, mean_lawWith_serve]
  rfl

/-! ## The client -/
def hostCode' : (x : Q F C C') → Core.Right F C C' → O F C C' (QV F C C' x × Core.Right F C C')
  | .inl (.inl x), u => (fun r => (r.1, r.2, u.2)) <$> hostCode (served N key (Copy.move N X)) (·.2.1.book) x u.1
  | .inl (.inr x), u => extraT N key x u
  | .inr x, u => moreR (Sure X) x u
theorem soonT_eq : soonT N X key (Sure X) = under (ro ν) (hostCode' N X key) := funext₂ fun x u => by
  rcases x with (x | x) | x
  · simp only [widest, wider, Core.beside, host_eq, under, hostCode', lawWith_map, PMF.map_comp]; rfl
  · rfl
  · rfl
/-- One call of the client, served. -/
def acts : (c : F.RunCall C C') → Steps p → Core.Right F C C' → O F C C' ((c.Reply × Steps p) × Core.Right F C C')
  | .inl (.inl (.inl (.inl z))), k, u => (fun y => ((y, k), u)) <$> hashed z
  | .inl (.inl (.inl (.inr x))), k, u => (fun r => ((r.1.1, k), (r.1.2, r.2), u.2)) <$> (Copy.move N X x u.1.1).serve (wireCode N key) u.1.2
  | .inl (.inl (.inr y)), k, u => pure ((∃ out, u.1.1.func.stand y.1 y.2 = .passed out, k), u)
  | .inl (.inr (.ready a)), k, u => pure ((u.1.1.Ready C k a, k), u)
  | .inl (.inr (.weights a v)), k, u => if u.1.1.Ready C k a ∧ u.1.1.Fixed u.1.1.func a then (fun y => ((some y, k), u)) <$> look (.hash (.weights a v))
      else pure ((none, k), u)
  | .inr y, k, u => pure (((), u.1.1.took k y.1 y.2), u)
theorem act_eq (c k u) : (act True c k).serve (hostCode' N X key) u = acts N X key c k u := by
  obtain ⟨⟨s, w⟩, K⟩ := u
  rcases c with (((z | x) | y) | a | ⟨a, v⟩) | y
  · simp only [act, acts, core, Heard.lower, via_call, serve_map, serve_call, hostCode', hostCode, Functor.map_map]
  · simp only [act, acts, core, Heard.lower, via_call, serve_map, serve_call, hostCode', hostCode, Over.served, serveWire_eq, Functor.map_map]
  · simp only [act, acts, core, Heard.lower, via_map, via_call, serve_map, serve_call, hostCode', Core.extraT, extraR, map_pure]
    cases s.func.stand y.1 y.2 <;> simp
  · rfl
  · simp only [act, acts, front, more, serve_seq, serve_call, hostCode', Core.extraT, extraR, moreR, pure_bind, true_imp_iff]
    split_ifs
    · simp only [serve_map, serve_call, hostCode', moreR, Functor.map_map]
    · rfl
  · rfl
variable (F C C') in
abbrev Virtual := (Steps p × Prop) × Core.Right F C C'
def codeL (c : F.RunCall C C') (u : Virtual F C C') : O F C C' (c.Reply × Virtual F C C') :=
  (fun r => (r.1.1, (r.1.2, u.1.2 ∨ ¬ Sure X u.2.1.1 u.2.1.2.1), r.2)) <$> acts N X key c u.1.1 u.2
theorem left_eq (P : F.RunEager C C' (Bytes × Sig)) (pk : PK) : odds (client True P pk) (soonT N X key (Sure X)) startR =
    mean (lawWith (under (ro ν) (codeL N X key)) P (((0, False), startR.1), fun _ => none)) fun r =>
      last pk r.1 r.2.2 (r.2.1.2.1.2.1.book.key ≠ none ∧ r.1.1 ∉ r.2.1.2.1.2.1.book.signed ∧ ¬ r.2.1.1.2 ∧ Sure X r.2.1.2.1.1 r.2.1.2.1.2.1) := by
  have := mean_lawWith_serve (ro ν) (hostCode' N X key) (client True P pk) startR.1 (fun _ => none) fun r => ind r.1.1
  have e : (fun c (u : Virtual F C C') => (fun r => (r.1.1, r.1.2, r.2)) <$> (step True c u.1).serve (hostCode' N X key) u.2) = codeL N X key :=
    funext₂ fun c u => by
      simp only [step, more, serve_seq, serve_call, hostCode', moreR, pure_bind, serve_map, act_eq, codeL, Functor.map_map]
  rw [odds, soonT_eq]
  refine this.symm.trans ?_
  rw [client, serve_seq, serve_serve_pair, e, bind_map_left, mean_lawWith_seq, mean_lawWith_serve]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨msg, σ'⟩, ⟨s, u⟩, T⟩ := r
  simp only [more, serve_seq, serve_call, hostCode', moreR, hostCode, map_pure, pure_bind]
  rw [accepts_via, serve_hashes _ hashed _ fun z s => by simp only [serve_call, hostCode', hostCode, Functor.map_map]]
  simp only [last, serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure]

/-! ## One step -/
omit D in
theorem leaves_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {x : Prog Q R α} (h : Leaves P x)
    (k : (z : Q) → σ → Prog Q' R' (R z × σ)) (s : σ) : Leaves (fun r => P r.1) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask z f ih => exact Client.Stay.any _ fun r => ih r.1 (h _) r.2
variable {μ N X key} (hm : ∀ x s, D.move (R := F.rings) C C'.1 N key x s = moveWith μ C C'.1 N key x s)
include hm
theorem plain_served {Y} {x : F.Relay C C' α} (h : Asks (Plain Y) x) (w) :
    (x.via fun | .inl z => call (R := Two (Two (Two (fun _ => Out) Wire.Move.Reply) fun _ : Name × Pledge p => Unit) (Hash.Ans (F.setting C C'))) (.inl (.inl z))
               | .inr z => call (R := Two (Two (Two (fun _ => Out) Wire.Move.Reply) fun _ : Name × Pledge p => Unit) (Hash.Ans (F.setting C C'))) (.inr z)).serve
      (pledgeCode μ N key) (w, Y) = (fun r => (r.1, r.2, Y)) <$> x.serve (wireCode N key) w := by
  refine Asks.serve (fun z ok s => ?_) h w
  rcases z with (z | z) | z
  · simp only [serve_call, pledgeCode, pledged, wireCode, via_map, via_call, Functor.map_map]
  · simp only [serve_call, pledgeCode, wireCode, hm]
    rw [← via_map]
    congr 1
    rcases z with (_ | _ | _) | ⟨_ | _ | ⟨n, x⟩ | _ | _, a, b⟩ <;> try first | exact ok.elim | rfl
    cases x <;> first | exact if_pos ok | rfl
  · simp only [serve_call, pledgeCode, wireCode, Functor.map_map]
omit hm D in
/-- The weights are answered after a rounding or a pledge. -/
theorem weights_served {w : Wire.State (R := F.rings)} {Y} {a v} (h : a ∈ w.1.book.rounded ∨ Y a ≠ none) :
    pledgeCode (C := C) (C' := C') μ N key (.inl (.inl (.inr (.hash (.weights a v))))) (w, Y) = (fun y => (some y, w, Y)) <$> look (.hash (.weights a v)) := by
  simp only [pledgeCode, pledged]
  split_ifs with e
  · rw [show moveWith μ C C'.1 N key (.hash (.weights a v)) w = _ from if_pos (h.resolve_right fun n => n e)]
    simp only [via_map, Wire.look, via_call, Functor.map_map]
  · simp only [via_map, Wire.look, via_call]
/-- The two sides hold the same copy, counts, game and tables, and the pledges are kept. -/
structure Alike (l : Virtual F C C' × Tab (ZV F C C')) (r : Real' F C C' × Tab (ZV F C C')) : Prop where
  (copy : r.1.1 = (l.1.2.1.1, l.1.1.1)) (game : r.1.2.1 = l.1.2.1.2) (tables : r.2 = l.2) (kept : Kept l.1.2.1.1 r.1.2.2)
omit hm in
def Lost (X : F.Rules C C') (l : Virtual F C C' × Tab (ZV F C C')) : Prop := l.1.1.2 ∨ ¬ Sure X l.1.2.1.1 l.1.2.1.2.1
theorem alike_step (x l r) (h : ¬ Lost X l ∧ Alike l r) : Coupled (fun a b => Lost X a.2 ∨ a.1 = b.1 ∧ ¬ Lost X a.2 ∧ Alike a.2 b.2) 1 0
    (under (ro ν) (codeL N X key) x l) (under (ro ν) (codeR μ N X key) x r) := by
  obtain ⟨⟨⟨k, lost⟩, ⟨c, w⟩, K⟩, T⟩ := l
  obtain ⟨⟨u, w', Y⟩, T'⟩ := r
  obtain ⟨n, e₁, e₂, e₃, kept⟩ := h
  obtain rfl : u = (c, k) := e₁
  obtain rfl : w' = w := e₂
  obtain rfl : T' = T := e₃
  have sure : Sure X c w'.1 := by_contra fun e => n (.inr e)
  have kept : Kept c Y := kept
  have same {β : Type} (z : O F C C' β) (f : β → (x.Reply × Steps p) × Core.Right F C C') (g : β → (x.Reply × F.Copy C C' × Steps p) × Wire.State × _)
      (e : acts N X key x k ((c, w'), K) = f <$> z) (e' : (translateCall N X x (c, k)).serve (pledgeCode μ N key) (w', Y) = g <$> z)
      (o : Leaves (fun y => (g y).1 = ((f y).1.1, (f y).2.1.1, (f y).1.2) ∧ (g y).2.1 = (f y).2.1.2 ∧
        (Sure X (f y).2.1.1 (f y).2.1.2.1 → Kept (f y).2.1.1 (g y).2.2)) z) :
      Coupled (fun a b => Lost X a.2 ∨ a.1 = b.1 ∧ ¬ Lost X a.2 ∧ Alike a.2 b.2) 1 0
        (under (ro ν) (codeL N X key) x (((k, lost), (c, w'), K), T')) (under (ro ν) (codeR μ N X key) x (((c, k), w', Y), T')) := by
    simp only [under, codeL, codeR, e, e', lawWith_map, PMF.map_comp]
    refine coupled_maps _ fun y hy => (Classical.em _).imp_right fun nl => ?_
    obtain ⟨a, b, d⟩ := lawWith_leaves o T' y hy
    exact ⟨(congrArg Prod.fst a).symm, nl, congrArg Prod.snd a, b, rfl, d (by_contra fun e => nl (.inr e))⟩
  rcases x with (((z | x) | y) | a | ⟨a, v⟩) | y
  · exact same (hashed z) _ (fun y => ((y, c, k), w', Y)) rfl
      (by simp only [translateCall, serve_map, serve_call, pledgeCode, pledged, via_map, via_call, Functor.map_map])
      (Client.Stay.all _ fun _ => ⟨rfl, rfl, fun _ => kept⟩)
  · by_cases hx : ∀ a v, x ≠ .hash (.weights a v)
    · refine same ((Copy.move N X x c).serve (wireCode N key) w') _ (fun r => ((r.1.1, r.1.2, k), r.2, Y)) rfl ?_
        (Client.Stay.imp (leaves_served (both (move_holds sure.fine x) (move_stays' sure.fine x)) _ _) fun r e => ⟨rfl, rfl, fun s a y z => ?_⟩)
      · simp only [translateCall, serve_map]
        erw [plain_served hm (plain_move sure kept x hx)]
        rw [Functor.map_map]
      · obtain ⟨u, v⟩ := fixed_stays sure s.fine (e.2 _ s.fine) e.1 (kept a y z).1
        exact ⟨u, v.trans (kept a y z).2⟩
    · push Not at hx
      obtain ⟨a, v, rfl⟩ := hx
      by_cases e : a ∈ c.desk.book.rounded
      · have e' : a ∈ w'.1.book.rounded := by rw [sure.fine.book]; exact e
        refine same (look (.hash (.weights a v))) (fun y => ((some y, k), (c, w'), K)) (fun y => ((some y, c, k), w', Y)) ?_ ?_
          (Client.Stay.all _ fun _ => ⟨rfl, rfl, fun _ => kept⟩)
        · simp only [acts, Copy.move, Desk.Answers, e, if_true, serve_map, Frame.relay, serve_call, wireCode, hm]
          rw [show moveWith μ C C'.1 N key (.hash (.weights a v)) w' = _ from if_pos e']
          simp only [via_map, Wire.look, via_call, Functor.map_map]
        · simp only [translateCall, Copy.move, Desk.Answers, e, if_true, serve_map, via_map, Frame.relay, via_call, serve_call, weights_served (.inl e'),
            Functor.map_map]
      · refine same (pure ()) (fun _ => ((none, k), (c, w'), K)) (fun _ => ((none, c, k), w', Y)) ?_ ?_ ⟨rfl, rfl, fun _ => kept⟩
        · simp only [acts, Copy.move, Desk.Answers, e, if_false]; rfl
        · simp only [translateCall, Copy.move, Desk.Answers, e, if_false]; rfl
  · exact same (pure ()) (fun _ => ((_, k), (c, w'), K)) (fun _ => ((_, c, k), w', Y)) rfl rfl ⟨rfl, rfl, fun _ => kept⟩
  · exact same (pure ()) (fun _ => ((_, k), (c, w'), K)) (fun _ => ((_, c, k), w', Y)) rfl rfl ⟨rfl, rfl, fun _ => kept⟩
  · by_cases e : c.Ready C k a ∧ c.Fixed c.func a
    · let Y' := if Started w'.1.book a ∧ Y a = none then update Y a (some (c.rounding a)) else Y
      refine same (look (.hash (.weights a v))) (fun y => ((some y, k), (c, w'), K)) (fun y => ((some y, c, k), w', Y')) (if_pos e) ?_
        (Client.Stay.all _ fun _ => ⟨rfl, rfl, fun _ b y z => ?_⟩)
      · have : a ∈ w'.1.book.rounded ∨ Y' a ≠ none := (sure.fixed a e.2).1.imp_right fun u => by
          unfold Y'
          split_ifs with t
          · rw [update_self]; nofun
          · exact fun z => t ⟨u, z⟩
        simp only [translateCall, if_pos e, serve_seq, serve_call, serve_map]
        show (fun r => ((r.1, c, k), r.2)) <$> pledgeCode μ N key _ (w', Y') = _
        rw [weights_served this, Functor.map_map]
      · dsimp only [Y'] at z
        split_ifs at z
        · by_cases t : b = a
          · subst t; rw [update_self] at z; exact ⟨e.2, Option.some.inj z⟩
          · rw [update_of_ne t] at z; exact kept b y z
        · exact kept b y z
    · exact same (pure ()) (fun _ => ((none, k), (c, w'), K)) (fun _ => ((none, c, k), w', Y)) (if_neg e)
        (by simp only [translateCall, if_neg e]; rfl) ⟨rfl, rfl, fun _ => kept⟩
  · exact same (pure ()) (fun _ => ((_, _), (c, w'), K)) (fun _ => ((_, c, _), w', Y)) rfl rfl ⟨rfl, rfl, fun _ => kept⟩
end Soon
open Soon

theorem keeps_pledges : Keeps := fun μ p F C C' X N g => by
  let := drawsBy μ
  refine ⟨Sure X, facts g, fun P => ?_⟩
  have one (pk a T Z) : last (F := F) (C := C) (C' := C') pk a T Z ≤ 1 := (mean_mono _ fun _ _ => ind_le_one _).trans (mean_const _ _).le
  rw [right_eq]
  refine ENNReal.toReal_mono (mean_ne_top _ fun kw => (mean_mono _ fun _ _ => one ..).trans (mean_const _ _).le) (mean_mono _ fun kw _ => ?_)
  rw [left_eq]
  refine doomed (Lost := Lost X) (Rel := fun l r => ¬ Lost X l ∧ Alike l r) (fun x s l r hr => ?_) (alike_step fun _ _ => rfl) (fun _ => one ..)
    (fun r l => (mean_congr _ fun y _ => ind_neg fun h => l.elim h.2.2.2.1 (· h.2.2.2.2)).trans (mean_const _ _)) ?_ _
    ((Classical.em _).imp_right fun h => ⟨h, rfl, rfl, rfl, nofun⟩)
  · rw [under, codeL, lawWith_map, PMF.map_comp] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact .inl l
  · rintro a ⟨l, T⟩ ⟨⟨u, w, Y⟩, T'⟩ ⟨-, -, e₁, e₂, -⟩
    obtain rfl : w = l.2.1.2 := e₁
    obtain rfl : T' = T := e₂
    exact mean_mono _ fun _ _ => ind_mono fun h => ⟨h.1, h.2.1, h.2.2.1⟩

end MoulinCores.Run
