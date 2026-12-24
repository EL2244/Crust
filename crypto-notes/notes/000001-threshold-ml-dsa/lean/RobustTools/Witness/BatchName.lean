import RobustTools.Witness.Batch
import SeedEngine.Proof.Game.ToIdealParsed
import SeedEngine.Proof.Game.MidPlain
/-! # The simulator of batches keeps the name of each run -/
noncomputable section
namespace RobustTools.Witness.Batch
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting Extra
open SeedEngine.Proof.Game (Ends.seq Ends.bind Ends.map Ends.map' Ends.via Ends.triv Plain.put_self Plain.put_ne)
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {Q α β : Type} {R : Q → Type} {rid : G.Dg}

theorem leaves_all {ι : Type} {P : ι → α → Prop} {p : Prog Q R α} (h : ∀ i, Common.Leaves (P i) p) : Common.Leaves (fun a => ∀ i, P i a) p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b fun i => h i b
  | ask x k ih => exact fun r => ih r fun i => h i r
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Common.Leaves P p) (k : ∀ a, P a → P' a) : Common.Leaves P' p := by
  rw [← bind_pure p]; exact Ends.bind h k
theorem put_all {A : Type} {P : A → Prop} {s : G.H → ℕ → A} (h : ∀ j k, P (s j k)) {i n a} (ha : P a) (j k) : P (Setting.put s i n a j k) := by
  by_cases e : j = i ∧ k = n
  · rw [e.1, e.2, Plain.put_self]; exact ha
  · rw [Plain.put_ne _ _ e]; exact h j k

/-- All copies and runs of the simulator lie on one name. -/
def Copies (rid : G.Dg) (s : G.Sim) : Prop := ∀ j k, ∀ c ∈ copied (s.runs j k), c.view.rid = rid
def OnName (rid : G.Dg) (s : E.Sim) : Prop := Copies rid s.base ∧ ∀ j k, ∀ L ∈ s.runs j k, L.view.rid = rid

theorem advance_rid (ask : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) (P j v sent e) :
    Common.Leaves (fun o => ∀ v' ∈ o, v'.rid = v.rid) (advance ask X P j v sent e) := by
  unfold advance
  dsimp only
  split
  · exact nofun
  · split
    · exact nofun
    · have last {p : Prop} [Decidable p] (w : G.View) (e : w.rid = v.rid) :
          Common.Leaves (V := R) (fun o : Option G.View => ∀ v' ∈ o, v'.rid = v.rid) (pure (if p then none else some w)) := by
        split_ifs; exacts [nofun, fun _ k => Option.some.inj k ▸ e]
      refine Ends.seq _ fun _ => ?_
      repeat' first | exact last _ rfl | split | refine Ends.seq _ fun _ => ?_
theorem sends_name {s : G.Sim} (h : Copies rid s) (N i n T) {c : G.Copy} (hc : c.view.rid = rid) :
    Common.Leaves (fun r => Copies rid r.2) (sends X N s i n c T) := by
  have live (m) : ∀ j k, ∀ c' ∈ copied (Setting.put s.runs i n (.live { c with sent := m }) j k), c'.view.rid = rid :=
    put_all (P := fun a => ∀ c' ∈ copied a, c'.view.rid = rid) h fun _ k => Option.some.inj k ▸ hc
  unfold sends
  dsimp only
  split
  · split
    · exact Ends.seq _ fun _ => live _
    · exact live _
  · exact Ends.seq _ fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => live _
theorem relays_name {s : E.Sim} (h : OnName rid s) (i n) {o : G.Sent × G.Sim} (ho : Copies rid o.2) :
    Common.Leaves (fun r => OnName rid r.2 ∧ ∀ y ∈ r.1, y.1.rid = rid) (relays i n s o) := by
  unfold relays
  split
  · next c _ e =>
    have k : c.view.rid = rid := ho i n c (by rw [e]; rfl)
    dsimp only
    split <;> exact Ends.seq _ fun _ => ⟨⟨ho, h.2⟩, fun _ e => Option.some.inj e ▸ k⟩
  · next c _ e => exact ⟨⟨ho, h.2⟩, fun _ e' => Option.some.inj e' ▸ ho i n c (by rw [e]; rfl)⟩
  · exact ⟨⟨ho, h.2⟩, nofun⟩
theorem speaks_view (L : G.Live) (t j) : Common.Leaves (·.2.view = L.view) (speaks (E := E) X L t j) := by
  unfold speaks Live.send
  split
  · refine Ends.map' (P := fun o => o.2.view = L.view) ?_ fun _ h => h
    dsimp only
    repeat' first | exact rfl | refine Ends.seq _ fun _ => ?_ | split
  · exact rfl
theorem OnName.put {s : E.Sim} (h : OnName rid s) {i n} {L : G.Live} (e : L.view.rid = rid) :
    OnName rid { s with runs := Setting.put s.runs i n (some L) } :=
  ⟨h.1, put_all (P := fun a : Option G.Live => ∀ L ∈ a, L.view.rid = rid) h.2 fun _ k => Option.some.inj k ▸ e⟩

variable {up : (c : G.Both) → Prog Q R (Both.Ans G c)} {s : E.Sim}
theorem go_name (h : OnName rid s) (i n) : Common.Leaves (fun r => OnName rid r.2) ((Extra.simulator X M up).go i n s) := by
  simp only [Extra.simulator]
  split
  · next L e => exact Ends.map' (Ends.via (speaks_view L _ i) _) fun o k => h.put (k ▸ h.2 i n L e)
  · next c _ e =>
    split
    · exact h
    · refine Ends.seq _ fun _ => Ends.map' (Ends.via (Ends.bind (P := fun r => Copies rid r.2) ?_ fun o k => relays_name h i n k) _) fun _ k => k.1
      simp only [Setting.simulator, e]
      split
      · split
        · exact Ends.seq _ fun _ => sends_name h.1 _ _ _ _ (h.1 i n c (by rw [e]; rfl))
        · exact Ends.map' (P := Copies rid) (Ends.map _ fun _ => put_all (P := fun a => ∀ c' ∈ copied a, c'.view.rid = rid) h.1 nofun) fun _ k => k
      · exact h.1
  · exact h
theorem reply_name (h : OnName rid s) (i n e) :
    Common.Leaves (fun r => OnName rid r.2 ∧ ∀ y ∈ r.1, y.1.rid = rid) ((Extra.simulator X M up).reply i n e s) := by
  simp only [Extra.simulator]
  split
  · next L hL =>
    have k := h.2 i n L hL
    refine Ends.map' (P := fun o => o.2.view.rid = rid ∧ ∀ y ∈ o.1, y.1.rid = rid) (Ends.via (Ends.bind (advance_rid ..) fun o ho => ?_) _)
      fun o k => ⟨h.put k.1, k.2⟩
    rcases o with _ | v
    · exact ⟨k, nofun⟩
    · exact Ends.map' (speaks_view _ _ i) fun o e => ⟨e ▸ (ho v rfl).trans k, fun _ e => Option.some.inj e ▸ (ho v rfl).trans k⟩
  · next c _ hc =>
    split
    · exact ⟨h, nofun⟩
    · refine Ends.seq _ fun _ => Ends.via (Ends.bind (P := fun r => Copies rid r.2) ?_ fun o k => relays_name h i n k) _
      unfold Extra.takes
      dsimp only
      split
      · split
        · refine Ends.bind (advance_rid ..) fun o ho => ?_
          rcases o with _ | v
          · exact h.1
          · dsimp only
            split <;> exact Ends.seq _ fun _ => sends_name h.1 _ _ _ _ ((ho v rfl).trans (h.1 i n c (by rw [hc]; rfl)))
        · exact h.1
      · exact h.1
  · exact ⟨h, nofun⟩
theorem redraws_name (h : OnName rid s) (y r T) : Common.Leaves (OnName rid) (redraws X M y r T s) := by
  unfold redraws
  split
  · exact h
  · refine Ends.seq _ fun o => ?_
    rcases o.spoil with _ | V
    · exact h
    · refine Ends.seq _ fun _ => ⟨h.1, fun j k L e => ?_⟩
      rcases e' : s.runs j k with _ | L'
      · simp only [e', Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.mem_def, Option.bind_eq_some_iff] at e
        obtain ⟨c, hc, e⟩ := e
        by_cases q : c.view.rid = r
        · rw [if_pos q] at e
          obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 e
          exact h.1 j k c hc
        · rw [if_neg q] at e; cases e
      · simp only [e', Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or, Option.mem_def, Option.some.injEq] at e
        exact e ▸ h.2 j k L' e'
theorem entry_name (h : OnName rid s) (m i n b u) : Common.Leaves (fun r => OnName rid r.2) ((Extra.simulator X M up).entry m i n b u s) := by
  simp only [Extra.simulator]
  split
  · refine Ends.bind (P := fun r : E.commits.Goal × E.Sim => OnName rid r.2) (Ends.via ?_ _) fun _ k _ => k
    unfold closes
    dsimp only
    split
    · exact h
    · rcases s.track u.req.prog u.view.rid with _ | T
      · exact h
      · simp only [Option.elim]
        split
        · exact h
        · exact Ends.map' (P := OnName rid) (redraws_name (by exact h) ..) fun _ k => k
  · exact fun _ => h
theorem start_name (h : OnName rid s) (i x y) : Common.Leaves (fun r => ∀ o ∈ r.1, X.parse x = some o.2.1 ∧ (o.2.2 = rid → OnName rid r.2))
    ((Extra.simulator X M up).start i x y s) ∧ Common.Leaves (fun r => r.1 = none → r.2 = s) ((Extra.simulator X M up).start i x y s) := by
  simp only [Extra.simulator]
  constructor <;> refine Ends.seq _ fun a => ?_ <;> split
  · next r n z e =>
    refine Ends.map' (P := fun o => r = rid → Copies rid o.2) (Ends.via ?_ _) fun o k _ e' => Option.some.inj e' ▸ ⟨e, fun e => ⟨k e, h.2⟩⟩
    simp only [Setting.simulator, e]
    exact Ends.seq _ fun _ e => put_all (P := fun a => ∀ c' ∈ copied a, c'.view.rid = rid) h.1 fun _ k => Option.some.inj k ▸ e
  · exact nofun
  · exact Ends.map _ nofun
  · exact fun _ => rfl

end RobustTools.Witness.Batch
