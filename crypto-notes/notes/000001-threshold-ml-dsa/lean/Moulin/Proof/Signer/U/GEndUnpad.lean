import Moulin.Proof.Signer.U.GEndCover
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {t : Trio G}

def NotesOk (m m' : Sim G) : Prop := ∀ c u a i, m.s.led c = some (u, a) → (m'.notes a.run i).tie = (m.notes a.run i).tie ∧
  (a.out2 = none → i ∈ a.took → (m'.notes a.run i).W = (m.notes a.run i).W)

variable {c : ℕ} {u : Run G} {a : Request G}

theorem first_tie (n : Note) (x : Fin 256 → Moulin.F) (of no : ℕ) (i : Fin 4) (mm : Bytes) (aw : Fin 768 → Fp) (sh : Digits) :
    Yields (fun z : (Fin 256 → Moulin.F) × Note => z.2.tie = n.tie) ((fun w : Vec 6 Fq => let p := pack (enc' 14 w)
      ((fun g => x g + elem fun b => p (finProdFinEquiv (g, b))), { n with W := aw + p })) <$>
      under of (.use (.commit no i mm aw sh)) 0) :=
  Yields.map (Yields.all fun w => by
    show (({ n with W := aw + pack (enc' 14 w) } : Note)).tie = n.tie
    rfl)

theorem aim_keeps (F : t.1.Facts O) (hl : t.1.1.s.led c = some (u, a)) :
    Yields (fun m' => Moves t.1.1.s m'.s (fun _ => False) ∧ NotesOk t.1.1 m') (t.1.1.aim u c a) := by
  obtain ⟨hw, hr, hd⟩ := led_iff.1 hl
  obtain ⟨P, key, rfl, W⟩ := waved_of F hl
  set m := t.1.1
  have same : ∀ (m' : Sim G) (f : Tn → Option Note), m'.notes = update m.notes a.run (fun i => (f i).getD (m.notes a.run i)) →
      (∀ i z, f i = some z → z.tie = (m.notes a.run i).tie ∧
        (∀ c' u' a1, m.s.led c' = some (u', a1) → a1.run = a.run → a1.out2 = none → i ∈ a1.took → z.W = (m.notes a.run i).W)) →
      NotesOk m m' := by
    intro m' f hn hf c' u' a1 i h1
    rw [hn]
    by_cases e : a1.run = a.run
    · rw [e, update_self]
      cases hfi : f i with
      | none => exact ⟨rfl, fun _ _ => rfl⟩
      | some z => exact ⟨(hf i z hfi).1, fun o t => (hf i z hfi).2 c' u' a1 h1 e o t⟩
    · rw [update_of_ne e]; exact ⟨rfl, fun _ _ => rfl⟩
  unfold Sim.aim
  split
  · rename_i v h2
    refine Yields.map ((Yields.onTries (P := fun i _ z => z.2.tie = (m.notes a.run i).tie) fun i x _ =>
      first_tie _ _ _ _ _ _ _ _).mono fun o ho => ⟨Moves.set hw rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        (fun e => by rw [h2] at e; cases e) fun _ => ⟨rfl, fun _ y => y⟩, same _ _ rfl fun i z e => ?_⟩)
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨x, hx, ht⟩ := ho i z' hz'
    refine ⟨ht, fun c' u' a1 h1 er o1 t1 => ?_⟩
    have ta : i ∈ a.took := ((W.out2 v h2 i).1).1 (by rw [hx]; rfl)
    have ne : c' ≠ c := fun e => by rw [e, hl] at h1; cases h1; rw [h2] at o1; cases o1
    obtain ⟨w1, r1, d1⟩ := led_iff.1 h1
    exact (Finset.disjoint_left.1 (Waves.Led.apart (D := t.1) (P := P) (key := key) ⟨hw, hr, hd⟩ F ne w1 er
      ⟨_, by rw [er]; exact hr, by rw [er] at r1; rw [hr] at r1; cases r1; exact d1⟩) t1 ta).elim
  · rename_i L v h2 h3
    refine Yields.map ((Yields.onTries (P := fun i _ z => z.2.tie = (m.notes a.run i).tie ∧ z.2.W = (m.notes a.run i).W)
      fun i x _ => Yields.map (Yields.all fun _ => ⟨rfl, rfl⟩)).mono fun o ho => ⟨Moves.set hw rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => h2) fun _ => ⟨rfl, fun _ y => y⟩, same _ _ rfl fun i z e => ?_⟩)
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨x, -, ht, hW⟩ := ho i z' hz'
    exact ⟨ht, fun _ _ _ _ _ _ _ => hW⟩
  · rename_i L v h2 h3 h4
    refine Yields.map (Yields.all fun sm => ⟨Moves.set hw rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => h2)
      fun _ => ⟨rfl, fun _ y => y⟩, same _ _ rfl fun i z e => ?_⟩)
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩
  · exact Yields.pure ⟨.refl, fun _ _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

theorem first_tells (n : Note) (x : Fin 256 → Moulin.F) (of no : ℕ) (i : Fin 4) (mm : Bytes) (aw : Fin 768 → Fp) (sh : Digits) :
    Tells (fun (z : (Fin 256 → Moulin.F) × Note) κ E => κ = of ∧ ∃ w, E = ⟨.commit no i mm aw sh, w⟩ ∧
      z.2 = { n with W := aw + pack (enc' 14 w) })
    ((fun w : Vec 6 Fq => let p := pack (enc' 14 w)
      ((fun g => x g + elem fun b => p (finProdFinEquiv (g, b))), { n with W := aw + p })) <$>
      under of (.use (.commit no i mm aw sh)) 0) :=
  Tells.map ((Tells.under_first of no i mm aw sh 0).mono fun w κ E ⟨e1, e2⟩ => ⟨e1, w, e2, by
    show ({ n with W := aw + pack (enc' 14 w) } : Note) = _
    rfl⟩)

def AimSays (m : Sim G) (c : ℕ) (u : Run G) (a : Request G) (m' : Sim G) (κ : ℕ) (E : Ent) : Prop :=
  ∃ v i x w, a.out2 = some v ∧ v i = some x ∧ κ = u.of ∧
    E = ⟨.commit (blockNo a.run i) i.2 a.m (a.dw i + (m.notes a.run i).mw) (shown u.row a.A (m.notes a.run i).tie), w⟩ ∧
    m'.notes a.run i = { m.notes a.run i with W := a.dw i + (m.notes a.run i).mw + pack (enc' 14 w) } ∧
    ∃ v', m'.s = m.s.request c { a with out2 := some v' }

theorem aim_tells (m : Sim G) (c : ℕ) (u : Run G) (a : Request G) : Tells (AimSays m c u a) (m.aim u c a) := by
  unfold Sim.aim
  split
  · rename_i v h2
    refine Tells.map ((Tells.onTries fun i x _ => first_tells _ _ _ _ _ _ _ _).mono
      fun o κ E ⟨i, x, z, hx, hz, hk, w, hE, hn⟩ => ⟨v, i, x, w, h2, hx, hk, hE, ?_, _, rfl⟩)
    show (update m.notes a.run fun i => ((o i).map (·.2)).getD (m.notes a.run i)) a.run i = _
    rw [update_self, hz]
    exact hn
  · refine Tells.map (Hush.tells ((Tells.onTries (S := fun _ _ _ _ _ => False) fun i x _ =>
      Hush.map (Hush.quiet _ _ _ fun u e w l => by cases e; exact l)).mono fun _ _ _ ⟨_, _, _, _, _, h⟩ => h))
  · exact Tells.map (Tells.draw _)
  · exact Tells.pure _

theorem answer_unpad_two {s : State G} {c : ℕ} {u : Run G} {b : Request G} {v : Tn → Option (Fin 256 → Moulin.F)}
    (hw : s.requests[c]? = some b) (hr : s.runs[b.run]? = some u) (h2 : b.out2 = some v) (tg : s.Tagged u.parties b.run b.start) :
    answer (.unpad c) s = pure (some (.digits v), s.request c { b with out2 := none }) := by
  simp only [answer, State.inRequest, hw, State.inRun, hr, Option.elim, State.tried, State.unpad, h2, if_pos tg]
  rfl

theorem unpad_led_step (F : t.1.Facts O) (I : Inv t) (hl : t.1.1.s.led c = some (u, a))
    (hu : (t.1.1.s.unpad u c a).isSome) :
    ∀ r ∈ (fixed O (lifted (x := .unpad c) t (t.1.1.aim u c a >>= fun m' => m'.play (.unpad c)))).support, Inv r.2 := by
  obtain ⟨hw, hr, hd⟩ := led_iff.1 hl
  obtain ⟨P, key, rfl, W⟩ := waved_of F hl
  set m := t.1.1
  refine step_of (f := fun _ => False) I (.unpad c) ?_ ?_
  · exact (aim_keeps F hl).bind fun m' ⟨hm, hn⟩ => Yields.play ((answer_moves (.unpad c) m'.s).mono fun o h =>
      ⟨Keeps.of_moves F (hm.trans (h.weaken fun _ e => e)) hn, fun _ _ _ _ e => e.elim⟩)
  · refine Tells.bind (aim_tells m c _ a) (fun m' => Tells.map (Tells.boxed _)) fun m' κ E hS => Yields.play ?_
    obtain ⟨v, i, x, w, h2, hx, hk, hE, hn, v', hs⟩ := hS
    have hc := (List.getElem?_eq_some_iff.1 hw).1
    have tg : m.s.Tagged (Run.batch P key).parties a.run a.start := by
      simp only [State.unpad, h2] at hu; split_ifs at hu with e; exacts [e, by cases hu]
    have hw' : m'.s.requests[c]? = some { a with out2 := some v' } := by
      rw [hs]; exact List.getElem?_set_self hc
    have hc' : c < m'.s.requests.length := (List.getElem?_eq_some_iff.1 hw').1
    have tg' : m'.s.Tagged (Run.batch P key).parties a.run a.start := by rw [hs]; exact tg
    rw [answer_unpad_two hw' (by rw [hs]; exact hr) rfl tg']
    refine Yields.pure ⟨fun no i' mm aw sh w' e' => ?_, fun no i' z e' => ?_⟩
    · rw [hE] at e'
      obtain ⟨h1, h3⟩ := Sigma.mk.inj_iff.1 e'
      simp only [Box.Use.commit.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
      cases h3
      refine ⟨c, _, { a with out2 := none }, i, led_iff.2 ⟨List.getElem?_set_self hc', by rw [hs]; exact hr, hd⟩,
        ((W.out2 v h2 i).1).1 (by rw [hx]; rfl), rfl, hk.symm, rfl, rfl, rfl, ?_, ?_⟩
      · show (m'.notes a.run i).W = _; rw [hn]
      · show _ = shown _ a.A (m'.notes a.run i).tie; rw [hn]
    · rw [hE] at e'; cases e'
end Moulin.Proof.FirmUp.End
