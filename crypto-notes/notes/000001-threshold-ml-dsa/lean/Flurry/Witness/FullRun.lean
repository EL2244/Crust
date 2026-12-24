import Flurry.Witness.FullSetup
import Flurry.Witness.FullSession
/-! # The honest run of the full game, from the list to the verifier's test -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey}

/-- The game's run, as one program on both hashes. -/
theorem run_eq {β : Type} {sk : Party G → I.SK} {dk : Party G → K.DK}
    (p : Rho × Mat → Prog (Call G ⊕ Ext G K) (Below G I K) (Many G 1 × Prop × Desk G I K))
    (out : Many G 1 × Prop × Desk G I K → Prop → Mem G → β) :
    Setup.run call (keyed sk dk) p out = aside GIn.law (do
      let a ← sample (unif (Rho × Mat)); let y ← (p a).serve (keyedBelow sk dk a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let r ← readingAll (real a.2) a.2 (fun _ ok _ m _ => out y.1 ok m) a.1 y.1.1 y.2.2
      pure (r.1 y.2.1 r.2)) := by
  have v {γ : Type} {h : (x : Bytes ⊕ GIn G) → Prog (Bytes ⊕ GIn G) (Low G) (Low G x)} (e : ∀ x, h x = call x)
      (q : Prog (Bytes ⊕ GIn G) (Low G) γ) : q.via h = q := by rw [show h = call from funext e, via_self]
  unfold Setup.run
  refine congrArg _ (congrArg (sample _ >>= ·) (funext fun a => ?_))
  dsimp only
  congr 1
  · congr 1; funext x s; cases x
    · exact v (by rintro (_ | _) <;> rfl) _
    · rfl
  · funext y
    exact congrArg (· >>= _) (v (by rintro (_ | _) <;> rfl) _)
theorem aside_left {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (p : Prog Z V α)
    (f : α → Prog (Z ⊕ Z') (Two V V') β) : aside ν ((p.via fun y => call (Sum.inl y)) >>= f) = p >>= fun a => aside ν (f a) := by
  have e (T) : (p.via fun y => (call (Sum.inl y) : Prog (Z ⊕ Z') (Two V V') _)).serve (keeps ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  rw [aside, serve_seq, e, bind_map_left, _root_.map_bind]; rfl
theorem same : Same := by
  intro G I K S 𝒜
  rw [chanceOf, game, aside_left]
  refine congrArg Pr (congrArg (_ >>= ·) (funext fun id => ?_))
  rw [aside_left]
  exact congrArg (_ >>= ·) (funext fun kem => congrArg (Prog.draw _) (funext fun own => run_eq _ Wins))
variable {g : (z : Bytes ⊕ GIn G) → Low G z}
theorem yields_can : Yields fun α (p : StateT (Secrets G) (Prog (Bytes ⊕ GIn G) (Low G)) α) x =>
    ∀ s P, P (x, s) → Can g P (p s) where
  pure _ _ _ _ h := h
  bind _ _ p _ _ _ hp hf s P h := (can_bind (p s) _).2 (hp s _ (hf s P h))
theorem can_reading {A rho} {f : Many G 1} {E : Prop → Mem G → Prop} (s P) (h : P ((fun m _ => E (allBy (fv g) rho A f) m), s)) :
    Can g P (readingAll (real A) A (fun _ ok _ m _ => E ok m) rho f s) :=
  have hF (x) (s P) (u : P (fv g x, s)) : Can g P ((real A).callH x s) := u
  have k : ∀ s P, P ((fun m _ => E (allBy (fv g) rho A f) m), s) → Can g P (readingAll (real A) A (fun _ ok _ m _ => E ok m) rho f s) :=
    yields_can.bind _ _ _ _ _ _ (yields_can.tests hF f) (yields_can.bind _ _ _ _ _ _ (yields_can.points hF f) (yields_can.pure _ _))
  k s P h
variable {Λ : Lasting G I K (fv g)} {S : Strings G K} {own : Party G → PairKey} {e : Roles G} {u : Draws G} {eS : ℝ}
variable (Λ S e u) in
/-- What holds after the coordinator's last move. -/
def Ended (o : Output G I 1) (d : Desk G I K) (m : Mem G) : Prop := Desked Λ S e.D d ∧ ∃ (r : Vouch G) (ct : Request G),
  o.f = ⟨r, .of u.a (key e u), e.msg, 1, le_rfl, fun _ => signature e (fv g) u⟩ ∧ o.V = e.D ∧ r.D = e.D ∧
  r.pk = (PK.of u.a (key e u)).encode ∧
  (∀ j ∈ e.D, o.vouches j = Λ.sig j (S.vouch [] r) ∧ (j, S.vouch [] r) ∈ d.signed ∧ (j, r) ∈ m.vouched) ∧ ct.S = e.S ∧
  ∀ i ∈ e.S, (i, r, e.msg, ct) ∈ m.revealed ∧ (i, ct, challenge e (fv g) u) ∈ m.charged
theorem play (fit : G.Fit eS) (ok : e.Ok) (pos : Possible e u) (words : Words e u g) (peak : G.Peak (challenge e (fv g) u)) (blank) :
    Can g (fun r => Ended Λ S e u r.1.1 r.1.2 r.2.1)
      (((coordinator e blank (u.a, fun i => (Λ.id i).1, fun i => (Λ.kem i).1)).serve
        (fun x => (host S False (fun i => (Λ.kem i).1) own x).run) ⟨none, fun i => (Λ.id i).1, fun _ _ => none, ∅, [], []⟩).serve
        (keyedBelow (fun i => (Λ.id i).2) (fun i => (Λ.kem i).2) u.a) (.empty, ⟨Mem.named, 0, 0, 0⟩)) := by
  rw [coordinator, serve_map, serve_map, can_map]
  refine Can.mono (P := fun r => ∃ x, r.1.1 = some x ∧ Ended Λ S e u x r.1.2 r.2.1) ?_ (by rintro ⟨⟨_, _⟩, _⟩ ⟨x, rfl, h⟩; exact h)
  let J := Λ.top u.a S own
  show J.W _ (_, _) fun x t => Ended Λ S e u x t.1 t.2.1
  refine J.bind (list_run fun out d ho hd => J.bind (J.among' (fun _ => ()) (fun E t => Desked Λ S E t.1 ∧
    t.2.2 = ⟨Mem.named, 0, 0, 0⟩ ∧ ∃ nm, t.2.1 = { Mem.empty with named := nm } ∧ ∀ j ∈ E, nm j = Λ.row own j) ?_
    ⟨hd, rfl, 0, rfl, nofun⟩ ?_))
  · rintro E - j hj hn - ⟨d, _, _⟩ ⟨hd, rfl, nm, rfl, f⟩
    refine join_run hd hn (ok.2.2.2.2.1 j hj) (fun i l => by rw [ho i j (ok.2.2.2.2.1 j hj i l.le) l]; rfl) fun d hd =>
      ⟨rfl, hd, rfl, _, rfl, fun i hi => ?_⟩
    by_cases c : i = j
    · subst c; exact update_self ..
    · exact (update_of_ne c ..).trans (f i ((mem_insert.1 hi).resolve_left c))
  rintro - ⟨d, _, _⟩ - - ⟨hd, rfl, nm, rfl, f⟩
  have sym : ∀ i ∈ e.D, ∀ j ∈ e.D, nm i j = nm j i := fun i hi j hj => by rw [f i hi, f j hj, Lasting.row_comm]
  let C (d : Desk G I K) (hd : Desked Λ S e.D d) : Core I K g u.a e.D :=
    core g (fun i => (Λ.id i).2) (fun i => (Λ.kem i).2) u.a S (fun i => (Λ.kem i).1) own d hd.1 hd.2.2.2.1
  have down {α : Type} {p : Plan G I K α} {d s} {P : α → Desk G I K × St G → Prop} (hd : Desked Λ S e.D d) (h : (C d hd).W p s fun x t => P x (d, t)) : J.W p (d, s) P :=
    J.mono (P := fun x t => t.1 = d ∧ P x (d, t.2)) h (by rintro _ ⟨_, _⟩ ⟨rfl, h⟩; exact h)
  refine J.bind (down hd (key_run _ ok pos words.1.symm sym fun k t kept keyed => ?_))
  refine J.bind (J.among' (fun j => Λ.sig j (S.vouch [] k.r)) (fun E t => Desked Λ S e.D t.1 ∧ Keyed e u nm _ k t.2 ∧
    ∀ i ∈ E, (i, S.vouch [] k.r) ∈ t.1.signed ∧ (i, k.r) ∈ t.2.1.vouched) ?_ ⟨hd, keyed, nofun⟩ ?_)
  · rintro E - j hj - - ⟨d, m, s⟩ ⟨hd, keyed, f⟩
    obtain ⟨⟨c, hc, made, i, checked, ⟨v, done⟩, vouch, -⟩, -⟩ := keyed.2.2 j hj
    refine J.bind (vouch_run hd hc done ⟨made, checked⟩ (J.pure ⟨by rw [vouch, i], hd.sign _, keyed, fun x hx => ?_⟩))
    dsimp only [Mem.afterVouch]; rw [vouch, i]
    rcases mem_insert.1 hx with rfl | hx
    exacts [⟨.head _, .head _⟩, ⟨.tail _ (f x hx).1, .tail _ (f x hx).2⟩]
  rintro v ⟨d, s⟩ hv' - ⟨hd, keyed, f⟩
  refine J.bind (down hd (handOver_run _ ok (kept.2.1 ▸ words.1.symm) kept keyed fun _ t ready e1 => ?_))
  refine J.bind (down hd (session_run _ fit ok pos words.2 sym kept peak ready fun t ct e2 e3 l => J.pure ⟨hd, k.r, ct, ?_, rfl,
    kept.1.1, kept.1.2.2.1 ▸ kept.1.2.2.2, fun j hj => ⟨hv' j hj, (f j hj).1, ?_⟩, e3, l⟩))
  · rw [kept.1.2.2.1]
  · rw [e2, e1]; exact (f j hj).2
theorem passes_ok {H} (h : Passes e H u) : okBy H (.of u.a (key e u)) e.msg (signature e H u) := by
  have w : w1At (.of u.a (key e u)) (signature e H u) (H (tilde e H u)) = highBits (commitment e u) :=
    w1At_of_close (k := .of u.a (key e u)) (o := H (tilde e H u)) h.2.2.1
  exact ⟨h.2.1, by show tilde e H u = take 48 (H (_ ++ w1Encode (w1At _ _ (H (tilde e H u))))); rw [w]; rfl⟩
theorem can_game (Λ : Lasting G I K (fv g)) (fit : G.Fit eS) (ok : e.Ok) (pos : Possible e u) (words : Words e u g)
    (pass : Passes e (fv g) u) (blank) :
    Can g (fun a => a) (game S (coordinator (I := I) e blank) (Outputs e (fv g) u Λ.toKeys)) := by
  refine (can_bind _ _).2 (can_left (can_each (fun i => (Λ.idGen i).can) ((can_bind _ _).2 (can_left (can_each
    (fun i => (Λ.kemGen i).can) ⟨0, PMF.mem_support_uniformOfFintype _, u.a, PMF.mem_support_uniformOfFintype _, ?_⟩)))))
  refine (can_bind (Prog.serve _ (front S False _ _ _ _ u.a) _) _).2 ?_
  rw [front, serve_bind', can_bind]
  refine (play (Λ := Λ) fit ok pos words pass.1 blank).mono ?_
  rintro ⟨⟨⟨f, V, vs⟩, d⟩, m, s⟩ ⟨hd, r, ct, rfl, rfl, hD, hpk, hv', hS, l⟩
  dsimp only at hd hv' l ⊢
  rw [serve_bind', can_bind]
  have hT : G.T ≤ #e.S := ok.1
  refine Can.mono (certified_run (P := fun _ t => Desked Λ S e.D t.1 ∧ t.2 = (m, s)) hd
    ⟨hD.ge, hT.trans (card_le_card ok.2.1)⟩ (fun j hj => ⟨(hv' j hj).1, (hv' j hj).2.1⟩) fun d hd => ⟨hd, rfl⟩) ?_
  rintro ⟨⟨_, d'⟩, _⟩ ⟨x, rfl, hd', rfl⟩
  refine (can_bind _ _).2 (can_reading _ _ ?_)
  have honest (i) (hi : i ∈ e.S) : i ∉ G.C := ok.2.2.2.2.1 i (ok.2.1 hi) i le_rfl
  obtain ⟨i, hi⟩ : e.S.Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt (fit.few.1.trans_le hT))
  exact ⟨⟨rfl, hd'.2.2.2.2, fun j hj => (hv' j hj).2.2, ⟨fun _ => passes_ok pass, fun i j _ => Subsingleton.elim i j, hpk, fun _ => rfl⟩,
    rfl, fun _ => pass.2.2.2, rfl, pass.1, ct, ⟨hS ▸ hT, ⟨i, mem_sdiff.2 ⟨hS ▸ hi, honest i hi⟩⟩,
      fun i hi => (l i (hS ▸ (mem_sdiff.1 hi).1)).1⟩, hS, fun i hi => (l i hi).2⟩, rfl, fun _ => rfl, hd'.2.1,
    fun i j a b => congrArg _ (hd'.2.2.1 i j a b).1⟩
theorem reaches : Reaches := by
  intro G eS fit I K S e blank g Λ u ok work pos words pass
  obtain ⟨Λ, rfl⟩ := Keys.Work.lasting (H := fv g) work
  exact both (can_game (g := g) Λ fit ok pos words pass blank)
end Flurry.Wit.Full
