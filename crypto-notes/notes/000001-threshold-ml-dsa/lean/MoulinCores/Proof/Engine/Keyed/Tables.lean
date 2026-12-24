import MoulinCores.Proof.Engine.Keyed.Couple
import SeedEngine.Keyed.Proof.Base

/-! # Second kind on keys: from tables by digest to tables by label -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Label Tested Rings With look Message Table cover secretsOf)
open Run.Frame Frame.Supply
open SeedEngine.Keyed.Proof (Ends.triv Ends.seq Ends.map Ends.via)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} {X : F.Rules C C'} {L : Later K} {B α : Type} {RB : B → Type}
  {opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)} {Z : K.setup.Simulator B RB} {w : K.Lots Z} {ν : Vec 5 Short → PMF Pair} {N : Counts}
  {key : Key} {u : St Z} {s' : F.Home C C'} {x : MoulinCores.Call p} {req : MoulinCores.Request p} {j : p.Party} {l : Label}

/-- The message on ideal pads, in the form of the message on rows. -/
theorem sendR_eq (due : Due L Z w u x s' req j l)
    (hm : ∀ a v, l = .release a v → s'.desk.marks a v = some (marks req.crew (pieces L Z w u.2.1 (L.name (title p (digests s' j) l))))) :
    sendR L Z w key (s', u.2) req j l = secretsOf l >>= fun sχ => look (.pads l) >>= fun ρ =>
      formed C' ⟨req.crew, s'.slots req l.attempt l.kit, marks req.crew (pieces L Z w u.2.1 (L.name (title p (digests s' j) l))), s'.lead j l.attempt⟩
        (s'.points key j l.attempt (req.nonce l.attempt.2) l.kit) (s'.noise l.attempt j) j l sχ
        (padsOf L Z w u.2.1 j (L.digest (title p (digests s' j) l), req.crew) l ρ) := by
  obtain ⟨o, ho, e⟩ := due.crew
  simp only [sendR, ownSend, via_bind, map_bind]
  refine congr (congrArg _ (by cases l <;> rfl)) (funext fun sχ => congrArg (Prog.ask _) (funext fun ρ => ?_))
  show _ <$> Prog.via _ (cover _ _ _ _ _ _) = formed _ _ _ _ _ _ _ _
  rw [cover_via (by intro; rfl), cover_add, formed, added, ho, Option.elim, known, e, due.digest]
  rw [show (s'.desk.setting req l).crew = req.crew from rfl, gather_add]
  simp only [padsOf, pads_split due.honest, ← add_assoc]
  cases l <;> try rfl
  simp only [MoulinCores.Wire.Desk.setting, hm _ _ rfl]
  rfl
theorem cover_calls {R : Rings p} {Q : Type} {A : Q → Type} {o : Q ⊕ MoulinCores.Wire.Table R → Bool} (h : ∀ z, o (.inr (.hash z)) = false) (s y) (m) :
    (cover (R := R) (A := A) C'.1 s y j l m).Calls o 0 := by
  cases l <;> try trivial
  simp only [cover]
  split
  exacts [⟨(congrArg Bool.toNat (h _)).le, fun _ => ⟨(congrArg Bool.toNat (h _)).le.trans (Nat.zero_le _), fun _ => trivial⟩⟩, trivial]
theorem at_cell {Q σ : Type} {A : Q → Type} (h : (c : Q) → σ → PMF (A c × σ)) (z T v) :
    coded F h (.inr z) (T, v) = (ro (Table.law (R := F.rings)) z T).map fun r => (r.1, r.2, v) := under_inr ..

/-- **A message under a title that meets no other is the same on both sides.** -/
theorem coupled_send {log tl} {s : Left X} {t : Right X} (n : Near s t) (seen : Seen L Z w tl u log s.2.2.1 s.2.2.2.1 t.1)
    (due : Due L Z w u x s' req j l) (res : ∀ j n o, u.1.results j n = some o → s'.results j n = some o)
    (agree : ∀ l t t', Titled s' l t → Titled s' l t' → t = t') (apart : ∀ l l' t, Titled s' l t → Titled s' l' t → l = l')
    (clean : ¬ Clash L (title p (digests s' j) l :: log)) :
    Coupled (fun a b => a.1 = b.1 ∧ Near a.2 b.2 ∧ b.2.2.2 = t.2.2 ∧ Seen L Z w (update tl l (some (title p (digests s' j) l))) (s', u.2)
      (title p (digests s' j) l :: log) a.2.2.2.1 a.2.2.2.2.1 b.2.1) 1 0
      (lawWith (left X) (sendT L Z w key (s', u.2) req j l) s) (lawWith (right X) (sendR L Z w key (s', u.2) req j l) t) := by
  obtain ⟨o, ho, crew⟩ := due.crew
  have tit := due.titled
  have dm := due.marks
  have form := sendR_eq (key := key) due
  unfold sendT
  dsimp only
  generalize title p (digests s' j) l = τ at *
  have old {t'} (q : tl l = some t') : t' = τ := agree l _ _ ((seen.used l t' q).2.1.stays res) tit
  have new {l' t'} (q : tl l = none) (q' : tl l' = some t') : L.digest τ ≠ L.digest t' ∧ L.name τ ≠ L.name t' := by
    have ne : τ ≠ t' := fun e => by
      rw [apart l l' τ tit (e ▸ (seen.used l' t' q').2.1.stays res), q'] at q; cases q
    have m := List.mem_cons_of_mem τ (seen.used l' t' q').1
    exact ⟨fun e => clean ⟨_, List.mem_cons_self, _, m, ne, .inl e⟩, fun e => clean ⟨_, List.mem_cons_self, _, m, ne, .inr e⟩⟩
  have cR : t.1 (.pads l) = (s.2.2.2.1 (use l, L.digest τ, req.crew)).map (asPads _ l) := by
    rcases q : tl l with _ | t'
    · rw [(seen.fresh l q).1, not_not.1 fun e => let ⟨_, _, q', e⟩ := seen.rows _ e; (new q q').1 e]; rfl
    · obtain rfl := old q
      obtain ⟨-, -, -, o', ho', ⟨ρ, a, b⟩, -⟩ := seen.used l _ q
      cases ho.symm.trans ho'
      rw [b, ← crew, a]; rfl
  have cD (a v) (e : l = .release a v) : t.1 (.secrets a v) = (s.2.2.1 (L.name τ)).map (· + sums req.crew (pieces L Z w u.2.1 (L.name τ))) ∧
      s'.desk.marks a v = some (marks req.crew (pieces L Z w u.2.1 (L.name τ))) := by
    subst e
    rw [dm]
    dsimp only
    rw [update_self, update_self]
    rcases q : tl (.release a v) with _ | t'
    · obtain ⟨c, d⟩ := (seen.fresh _ q).2 a v rfl
      rw [c, d, not_not.1 fun e => let ⟨_, _, q', e⟩ := seen.pieces _ e; (new q q').2 e]; exact ⟨rfl, rfl⟩
    · obtain rfl := old q
      obtain ⟨-, -, -, o', ho', -, i⟩ := seen.used _ _ q
      cases ho.symm.trans ho'
      obtain ⟨y, b, c, d⟩ := i a v rfl
      rw [b, c, d, crew]; exact ⟨rfl, rfl⟩
  have others (a v) (e : Label.release a v ≠ l) : s'.desk.marks a v = u.1.desk.marks a v := by
    rw [dm]
    rcases l with _ | _ | ⟨a', v'⟩ <;> try rfl
    by_cases q : a = a'
    · subst q; dsimp only; rw [update_self, update_of_ne fun q => e (by rw [q])]
    · exact congrFun (update_of_ne q ..) v
  rw [form fun a v e => (cD a v e).2, lawWith_seq, lawWith_seq]
  refine coupled_seq (Rel := fun a b => a.1 = b.1 ∧ Near a.2 b.2 ∧ b.2.2.2 = t.2.2 ∧ a.2.2.2.2.1 = s.2.2.2.1 ∧ (∀ d y, s.2.2.1 d = some y → a.2.2.2.1 d = some y) ∧
    (∀ d, a.2.2.2.1 d ≠ none → s.2.2.1 d ≠ none ∨ d = L.name τ) ∧ (∀ z, Secret z → (∀ a v, l = .release a v → z ≠ .secrets a v) → b.2.1 z = t.1 z) ∧
    ∀ a' v, l = .release a' v → ∃ y, a.2.2.2.1 (L.name τ) = some y ∧ b.2.1 (.secrets a' v) = some (y + sums req.crew (pieces L Z w u.2.1 (L.name τ)))) ?_ ?_
  · rcases l with _ | _ | ⟨a, v⟩
    iterate 2 exact .pure ⟨rfl, n, rfl, rfl, fun _ _ => id, fun _ => .inl, fun _ _ _ => rfl, nofun⟩
    obtain ⟨T, TH, TD, TR, f⟩ := s
    obtain ⟨T', v'⟩ := t
    show Coupled _ 1 0 ((left X (.inl (.inl (.inr _))) _).bind _) ((right X (.inr (.secrets a v)) _).bind _)
    rw [left, right, at_piece, at_cell]
    simp only [PMF.bind_map]
    refine coupled_seq (coupled_cell (fun _ : F.Dg => unif F.rings.Secrets) Table.law (z := L.name τ) (z' := .secrets a v) (T := TD) (T' := T')
      (e := (· + sums req.crew (pieces L Z w u.2.1 (L.name τ)))) (coupled_unif (Equiv.addRight _)) (cD a v rfl).1) fun c d q => ?_
    obtain ⟨e, g, g'⟩ := q
    have near : Near (X := X) (T, TH, c.2, TR, f) (d.2, v') := ⟨fun z => (n.hash z).trans (g'.other (.hash z) nofun).symm, n.outer, n.below⟩
    refine (coupled_code ((fun χ => (d.1, χ)) <$> look (.hash (.weights a v))) (Calls.call_zero rfl 0).map near
      (walk_leaves (Calls.call_zero rfl 0).map (Ends.triv _) _)).mono ?_ le_rfl le_rfl |>.of_eqs (by rw [← e]; rfl) rfl
    rintro a' b ⟨e₁, e₂, e₃, -, e₄⟩
    refine ⟨e₁, e₂, e₄, e₃.rows, fun y z q => e₃.pieces ▸ g.keeps q, fun y q => ?_, fun z h q => (e₃.cells z h).trans (g'.other z (q a v rfl)), ?_⟩
    · by_cases r : y = L.name τ
      exacts [.inr r, .inl fun z => q ((congrFun e₃.pieces y).trans ((g.other y r).trans z))]
    · rintro _ _ ⟨⟩
      exact ⟨c.1, e₃.pieces ▸ g.here, (e₃.cells _ rfl).trans (g'.here.trans (congrArg some e.symm))⟩
  rintro ⟨sχ, T, TH, TD, TR, f⟩ ⟨_, T', v'⟩ ⟨rfl, n₁, k₀ : v'.2 = _, rfl : TR = _, k₁, k₂, k₃, k₄⟩
  have kp (l') : T' (.pads l') = t.1 (.pads l') := k₃ (.pads l') rfl fun _ _ _ => nofun
  have ks (a v) (r : Label.release a v ≠ l) : T' (.secrets a v) = t.1 (.secrets a v) := k₃ (.secrets a v) rfl fun _ _ e q => r (by cases q; exact e.symm)
  show Coupled _ 1 0 ((left X (.inl (.inl (.inl (.inr _)))) _).bind _) ((right X (.inr (.pads l)) _).bind _)
  rw [left, right, at_row, at_cell]
  simp only [PMF.bind_map]
  refine coupled_seq (coupled_cell (rowLaw _) Table.law (z := (use l, L.digest τ, req.crew)) (z' := .pads l) (T := s.2.2.2.1) (T' := T') (e := asPads _ l)
    (coupled_pads _ l) ((kp l).trans cR)) fun c d q => ?_
  obtain ⟨e, g, g'⟩ := q
  have near : Near (X := X) (T, TH, TD, c.2, f) (d.2, v') := ⟨fun z => (n₁.hash z).trans (g'.other (.hash z) nofun).symm, n₁.outer, n₁.below⟩
  refine (coupled_code (formed C' _ _ _ j l sχ (padsOf L Z w u.2.1 j _ l d.1)) (cover_calls (fun _ => rfl) ..) near
    (walk_leaves (cover_calls (fun _ => rfl) ..) (Ends.triv _) _)).mono ?_ le_rfl le_rfl |>.of_eqs
      (by rw [← e, lifted, formed, cover_via (by intro; rfl)]; rfl) rfl
  rintro a b ⟨e₁, e₂, e₃, -, e₄⟩
  have cp (l') (r : l' ≠ l) : b.2.1 (.pads l') = t.1 (.pads l') := (e₃.cells (.pads l') rfl).trans ((g'.other (.pads l') (by simpa using r)).trans (kp l'))
  have cs (a v) : b.2.1 (.secrets a v) = T' (.secrets a v) := (e₃.cells (.secrets a v) rfl).trans (g'.other (.secrets a v) nofun)
  have kept {l' t'} (q : tl l' = some t') : update tl l (some τ) l' = some t' := by
    by_cases r : l' = l
    · subst r; rw [update_self, old q]
    · rw [update_of_ne r, q]
  have pe : a.2.2.2.1 = TD := e₃.pieces
  have re : a.2.2.2.2.1 = c.2 := e₃.rows
  rw [pe, re]
  refine ⟨e₁, e₂, e₄.trans k₀, fun l' q => ?_, fun l' t' q => ?_, fun r q => ?_, fun y q => ?_⟩
  · have ne : l' ≠ l := fun e => by rw [e, update_self] at q; cases q
    rw [update_of_ne ne] at q
    refine ⟨(cp _ ne).trans (seen.fresh l' q).1, ?_⟩
    rintro a v rfl
    exact ⟨(cs a v).trans ((ks a v ne).trans ((seen.fresh _ q).2 a v rfl).1), (others a v ne).trans ((seen.fresh _ q).2 a v rfl).2⟩
  · by_cases r : l' = l
    · subst r
      rw [update_self] at q
      cases q
      refine ⟨List.mem_cons_self, tit, ⟨j, due.keyed⟩, o, ho, ?_, fun a v r => ?_⟩
      · rw [crew]; exact ⟨c.1, g.here, (e₃.cells _ rfl).trans (g'.here.trans (congrArg some e.symm))⟩
      obtain ⟨y, y₁, y₂⟩ := k₄ a v r
      exact ⟨y, y₁, crew ▸ (cs a v).trans y₂, crew ▸ (cD a v r).2⟩
    · rw [update_of_ne r] at q
      obtain ⟨y₁, y₂, y₃, o', y₄, ⟨ρ, y₅, y₆⟩, y₇⟩ := seen.used l' t' q
      refine ⟨List.mem_cons_of_mem _ y₁, y₂.stays res, y₃, o', y₄, ⟨ρ, g.keeps y₅, (cp _ r).trans y₆⟩, ?_⟩
      rintro a v rfl
      obtain ⟨y, z₁, z₂, z₃⟩ := y₇ a v rfl
      exact ⟨y, k₁ _ _ z₁, (cs a v).trans ((ks a v r).trans z₂), (others a v r).trans z₃⟩
  · by_cases e : r = (use l, L.digest τ, req.crew)
    · exact ⟨l, τ, update_self .., e ▸ rfl⟩
    · obtain ⟨l', t', a, b⟩ := seen.rows r (g.other r e ▸ q)
      exact ⟨l', t', kept a, b⟩
  · rcases k₂ y q with e | e
    · obtain ⟨l', t', a, b⟩ := seen.pieces y e
      exact ⟨l', t', kept a, b⟩
    · exact ⟨l, τ, update_self .., e⟩

/-! ## The moves -/
theorem calls_quiet {Q Q' σ β : Type} {A : Q → Type} {A' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {h : (c : Q) → σ → Prog Q' A' (A c × σ)}
    (hh : ∀ c s, o c = false → (h c s).Calls o' 0) {y : Prog Q A β} (hy : y.Calls o 0) (s : σ) : (y.serve h s).Calls o' 0 := by
  induction y generalizing s with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (hy b) s
  | ask c k ih => exact Calls.bind_le (a := 0) (b := 0) (hh c s (by simpa using hy.1)) (fun r => ih r.1 (by simpa using hy.2 r.1) r.2) le_rfl
/-- A step after the message, among the moves of the game on the functionality. -/
def lateMove : Bytes ⊕ F.Turn (F.setting C C').Adv → Bool | .inr (.late ..) => true | _ => false
theorem hosting_quiet (c s) (e : lateMove c = false) : (Swap.hosting ν N (Swap.barePorts F C C') key c s).Calls secret 0 := by
  have port' {β : Type} (y : Prog (F.setting C C').Both (Both.Ans _) β) : (port (F := F) y).Calls secret 0 := by
    unfold port; exact Stack.via_none (fun _ => by exact Calls.call_zero rfl 0) y 0
  rcases c with z | z | ⟨a, b⟩ | j | ⟨j, o | x⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z <;> simp only [Swap.hosting, turnWith, Frame.turn]
  · exact (Calls.call_zero rfl 0).map
  · exact Calls.ite (Calls.call_zero rfl _).map trivial
  · generalize Finset.toList _ = l
    exact Calls.ite trivial (Calls.ite (Calls.bind_le (b := 0) (Swap.calls_forM (k := 0) (fun i => port' _) l) (fun _ => Calls.pure _ 0) (by simp)) trivial)
  · exact Calls.ite trivial (port' _).map
  · refine Calls.ite ?_ (port' _).map
    split
    exacts [trivial, Calls.sample_bind fun _ => Calls.bind_le (a := 0) (b := 0) (port' _) (fun a => by split <;> trivial) le_rfl]
  · exact (port' _).map
  · split
    exacts [Calls.ite (Calls.bind_le (a := 0) (b := 0) (port' _) (fun a => by split <;> trivial) le_rfl) trivial, trivial]
  · trivial
  · cases e
  · exact (port' _).map
theorem down_quiet {β : Type} (y : Prog (K.Port B) (Port.Ans RB) β) (s) : (down X opens Z w y s).Calls lateMove 0 := by
  refine Calls.map (calls_quiet (o := fun _ => false) (fun c _ _ => Calls.map ?_) (Calls.none _ 0) _)
  rcases c with (_ | _ | _ | _ | _ | _) | _
  exacts [trivial, Calls.call_zero rfl 0, Calls.call_zero rfl 0, trivial, trivial, trivial, Calls.call_zero rfl 0]
attribute [local irreducible] down in
/-- A move but a step after the message reads no pad and no secret. -/
theorem common_calls (c) (h : ∀ x m, c ≠ .inr (.inl (.late x m))) : (common X L opens Z w ν N key c u).Calls secret 0 := by
  have one (c : Bytes ⊕ F.Turn (F.setting C C').Adv) (e : lateMove c = false) : (Stack.move c).Calls lateMove 0 := Calls.call_zero e 0
  have main : (relay X L opens Z w c u.2).Calls lateMove 0 := by
    rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨x, m⟩ | _) | _
    · rw [relay]; refine Calls.map (one _ ?_); rfl
    · rw [relay]; refine Calls.map (one _ ?_); rfl
    · rw [relay]; refine Calls.map (one _ ?_); rfl
    · rw [relay]; exact down_quiet _ _
    · rw [relay]; exact down_quiet _ _
    · rw [relay]; refine Calls.map (one _ ?_); rfl
    · rw [relay]; refine Calls.map (one _ ?_); rfl
    · exact absurd rfl (h x m)
    · rw [relay]; exact down_quiet _ _
    · rw [relay]; exact Calls.map (down_quiet _ _)
  exact Calls.map (calls_quiet (fun c s e => hosting_quiet (ν := ν) (N := N) (key := key) c s e) main u.1)
theorem host_common {Q : Type} {A : Q → Type} {emb snd c} (h : ∀ x m, c ≠ .inr (.inl (.late x m))) (u) :
    hostBy (Q := Q) (A := A) X L opens Z w ν N key emb snd c u = (fun r => (r.1, r.2, u.2)) <$> lifted emb (common X L opens Z w ν N key c u.1) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨x, m⟩ | _) | _ <;> first | exact absurd rfl (h x m) | rfl
theorem step_same (t : Notes F C C') (x r m) : (t.step x r m).keyed = t.keyed ∧ (t.step x r m).orders = t.orders := by
  unfold Notes.step; split <;> exact ⟨rfl, rfl⟩
variable (L w) in
/-- The two games stand alike. -/
structure Abreast (Inv : St Z → Below X → Prop) (a : (St Z × List (Title F.Dg)) × Left X) (b : (St Z × List (Title F.Dg)) × Right X) : Prop where
  same : a.1 = b.1
  near : Near a.2 b.2
  inv : Inv b.1.1 b.2.2.2
  seen : ∃ tl, Seen L Z w tl b.1.1 b.1.2 a.2.2.2.1 a.2.2.2.2.1 b.2.1
theorem coupled_host {Inv} (kept : Kept X L opens Z w ν N key Inv) (c a b) (r : Abreast L w Inv a b) :
    Coupled (fun y z => Clash L y.2.1.2 ∨ y.1 = z.1 ∧ Abreast L w Inv y.2 z.2) 1 0
      (under (left X) (hostBy X L opens Z w ν N key tallCall (sendT L Z w key)) c a) (under (right X) (hostBy X L opens Z w ν N key call (sendR L Z w key)) c b) := by
  obtain ⟨_, s⟩ := a
  obtain ⟨⟨u, log⟩, t⟩ := b
  obtain ⟨rfl : _ = (u, log), n, inv, tl, seen⟩ := r
  refine Coupled.map ?_
  by_cases h : ∀ x m, c ≠ .inr (.inl (.late x m))
  · rw [host_common h, host_common h, lawWith_map, lawWith_map, lifted_self]
    exact Coupled.map ((coupled_code _ (common_calls c h) n (kept.common c u _ h inv)).mono (fun y z ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ =>
      .inr ⟨congrArg Prod.fst e₁, by rw [e₁], e₂, e₄, tl, e₃.pieces ▸ e₃.rows ▸ seen.stays e₅ e₆ e₃.cells⟩) le_rfl le_rfl)
  obtain ⟨x, m, rfl⟩ : ∃ x m, c = .inr (.inl (.late x m)) := by simpa using h
  simp only [hostBy, lateBy]
  split
  swap
  · exact .pure (.inr ⟨rfl, rfl, n, inv, tl, seen⟩)
  rename_i g
  rw [lawWith_seq, lawWith_seq]
  let y : F.Code (F.setting C C').Both (Both.Ans _) _ :=
    ((Book.step C N x u.1.desk.book).via (R' := fun _ : Bytes => Out) fun | .inl z => call z | .inr z => pure z.refuse).via hashed
  refine coupled_seq ((coupled_code y (Stack.via_none (fun _ => Calls.call_zero rfl 0) _ 0) n
    (walk_leaves (Stack.via_none (fun _ => Calls.call_zero rfl 0) _ 0) (Ends.via (kept.late x u _ g.1 g.2.2 inv) _) _)).of_eqs ?_ ?_) ?_
  · simp only [y, lifted, via_via]; congr; funext c; rcases c with _ | _ <;> rfl
  · simp only [y, via_via]; congr; funext c; rcases c with _ | _ <;> rfl
  rintro ⟨r, s₁⟩ ⟨_, t₁⟩ ⟨rfl, n₁, e, ⟨i, st, d⟩, f⟩
  dsimp only at i st d f ⊢
  have seen₁ : Seen L Z w tl u log s₁.2.2.1 s₁.2.2.2.1 t₁.1 := e.pieces ▸ e.rows ▸ seen.stays ⟨fun _ _ _ => id, fun _ => id, fun _ => rfl, fun _ _ => id⟩ rfl e.cells
  generalize booked L Z w x u r = b at *
  obtain ⟨s', _ | ⟨⟨j, l⟩, req⟩⟩ := b
  · exact .pure (.inr ⟨rfl, rfl, n₁, f ▸ i, tl, seen₁.stays st d fun _ _ => rfl⟩)
  dsimp only
  rw [lawWith_seq, lawWith_seq]
  by_cases clash : Clash L (title p (digests s' j) l :: log)
  · exact coupled_all _ fun y hy _ => .inl (by
      obtain ⟨_, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      cases mem_lawWith_pure.1 hy
      exact clash)
  refine coupled_seq (coupled_send n₁ seen₁ d st.results (fun l t t' => kept.agree _ _ l t t' i) (fun l l' t => kept.apart _ _ l l' t i) clash) ?_
  rintro ⟨v, s₂⟩ ⟨_, t₂⟩ ⟨rfl, n₂, f₂, seen₂⟩
  exact .pure (.inr ⟨rfl, rfl, n₂, (f₂.trans f) ▸ i, _, seen₂.stays ⟨fun _ _ _ => id, (step_same ..).1.ge, fun _ => rfl, fun _ _ q => (congrArg (·[_]?) (step_same u.2.2 x r.1 (some l)).2).trans q⟩ rfl
    fun _ _ => rfl⟩)
theorem host_log {Q : Type} {A : Q → Type} (emb snd c u) :
    Leaves (fun r => ∀ t ∈ u.2, t ∈ r.2.2) (hostBy (Q := Q) (A := A) X L opens Z w ν N key emb snd c u) := by
  by_cases h : ∀ x m, c ≠ .inr (.inl (.late x m))
  · rw [host_common h]; exact Ends.map _ fun _ _ => id
  obtain ⟨x, m, rfl⟩ : ∃ x m, c = .inr (.inl (.late x m)) := by simpa using h
  simp only [hostBy, lateBy]
  split
  · refine Ends.seq _ fun r => ?_
    split
    exacts [Ends.seq _ fun _ _ => List.mem_cons_of_mem _, fun _ => id]
  · exact fun _ => id

theorem stepTables (kept : StepKept) : StepTables := fun p F C C' K X L N ν B RB opens Z w P ε _ _ ok => by
  have slots : Slotted F.rings := ok.slots
  rw [starPr, starPr, Env.Pr, Env.Pr, law_star, law_star, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_ind_le_one _ _)) (mean_mono _ fun f hf => ?_)
  rw [closed_law _ _ _ _ _ _ _ _ slots, right_law, PMF.map_comp, PMF.map_comp, mean_map, mean_map]
  refine mean_coupled (fun a : (Prop × List (Title F.Dg)) × Left X => Clean L a.1) (fun b : (Prop × List (Title F.Dg)) × Right X => b.1.1) ?_
  simp only [inner, lawWith_sample_seq]
  refine coupled_binds _ fun key _ => coupled_binds _ fun o _ => ?_
  obtain ⟨Inv, k⟩ := kept p F C C' K X L N ν B RB opens Z w key
  rw [lawWith_seq, lawWith_seq, lawWith_serve, lawWith_serve]
  refine coupled_seq (Coupled.map (Rel := fun a b => Clash L a.1.2.2 ∨ a.1 = b.1 ∧ Near a.2 b.2) ((run_until (Bad := fun a => Clash L a.1.2)
    (coupled_host k) (fun c a ⟨t, h, t', h', e⟩ r hr => ?_) (P o) (t := (_, fun _ => none, fun _ => none, f)) ⟨rfl, ⟨fun _ => rfl, rfl, rfl⟩, k.first f hf, fun _ => none,
      fun _ _ => ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩, nofun, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩).mono
      (fun a b e => e.imp id fun e => ⟨Prod.ext e.1 e.2.same, e.2.near⟩) le_rfl le_rfl)) ?_
  swap
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := lawWith_leaves (host_log _ _ c a.1) _ y hy
    exact ⟨t, this t h, t', this t' h', e⟩
  rintro ⟨r, s⟩ ⟨_, t⟩ (e | ⟨rfl, n⟩)
  · exact coupled_all _ fun y hy _ c => (c.2 (lawWith_leaves (P := fun y : Prop × List (Title F.Dg) => y.2 = r.2.2)
      (Ends.seq _ fun _ => by exact rfl) _ y hy ▸ e)).elim
  · let y : F.Code (F.setting C C').Both (Both.Ans _) (Prop × List (Title F.Dg)) := accepts hashed 55 key.pub.pk r.1.1 r.1.2 >>= fun a =>
      pure (a ∧ r.2.1.1.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.1.1.desk.book.signed, r.2.2)
    have q (o : ((F.setting C C').Both ⊕ Bytes) ⊕ Table F.rings → Bool) (h : ∀ z, o (.inl (.inr z)) = false) : y.Calls o 0 :=
      Calls.bind_le (Calls.accepts (hash := hashed) (k := 0) (fun z => Calls.call_zero (h z) 0) _ _ _ _) (fun _ => Calls.pure _ 0) le_rfl
    refine ((coupled_code y (q _ fun _ => rfl) n (walk_leaves (q _ fun _ => rfl) (Ends.triv _) _)).mono (fun a b e c => e.1 ▸ c.1) le_rfl le_rfl).of_eqs ?_ rfl
    simp only [y, lifted, via_bind, via_accepts', via_pure]
    congr 3

end MoulinCores.Run.Keyed
