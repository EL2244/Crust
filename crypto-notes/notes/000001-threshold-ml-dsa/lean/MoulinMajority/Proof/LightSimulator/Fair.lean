import MoulinMajority.Proof.LightSimulator.First
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {w w' : World G} {K L : Tabs G} {I J : SessionId G} {i j : Party G} {Λ : PMF (Tabs G)}

def put (I : SessionId G) (j : Party G) (U : Table G) (L : Tabs G) : Tabs G :=
  L.map fun e => if e.1 = I then (e.1, pick (Row (partiesOf I.1) j) U e.2) else e
theorem put_keys (U : Table G) : (put I j U L).map (·.1) = L.map (·.1) := by
  rw [put, List.map_map]
  exact List.map_congr_left fun e _ => by simp only [comp]; split_ifs <;> rfl
theorem put_lookup (U : Table G) : (put I j U L).lookup J = (L.lookup J).map (if J = I then pick (Row (partiesOf I.1) j) U else id) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨J', T⟩ := e
    have u : put I j U ((J', T) :: L) = (J', if J' = I then pick (Row (partiesOf I.1) j) U T else T) :: put I j U L := by
      simp only [put, List.map_cons]; split_ifs <;> rfl
    rw [u, List.lookup_cons, List.lookup_cons]
    by_cases h : J = J'
    · subst h; simp only [beq_self_eq_true, Option.map_some]; split_ifs <;> rfl
    · rw [show (J == J') = false from by simpa using h]; exact ih
theorem put_absent (U : Table G) (h : I ∉ L.map (·.1)) : put I j U L = L :=
  (List.map_congr_left fun e m => if_neg fun q : e.1 = I => h (q ▸ List.mem_map_of_mem m)).trans (List.map_id' _)
theorem Fits.put (h : Fits K L) (U : Table G) : Fits K (LightSimulator.put I j U L) := by
  refine ⟨(put_keys U).trans h.keys, fun J a ha b hb => Eq.trans ?_ (h.same J a ha b hb)⟩
  simp only [tab, put_lookup]
  cases L.lookup J with
  | none => rfl
  | some T =>
    by_cases e : J = I
    · subst e
      simp only [if_true, Option.map_some, Option.getD_some, pick]
      exact if_neg fun r => r.elim (fun r => r.2 hb) fun r => r.2 ha
    · simp only [if_neg e, Option.map_some, id]
theorem put_comm (hi : i ∈ partiesOf I.1) (hj : j ∈ partiesOf J.1) (ne : ¬ (I = J ∧ i = j)) (U V : Table G) :
    put I i U (put J j V L) = put J j V (put I i U L) := by
  simp only [put, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [comp]
  by_cases p : e.1 = I <;> by_cases q : e.1 = J
  · obtain rfl : I = J := p.symm.trans q
    simp only [if_pos p]
    refine Prod.ext rfl (funext fun a => funext fun b => ?_)
    simp only [pick]
    split_ifs with u v
    · exact (ne ⟨rfl, by
        rcases u with ⟨rfl, u⟩ | ⟨rfl, u⟩ <;> rcases v with ⟨v, v'⟩ | ⟨v, v'⟩
        exacts [v, (v' hi).elim, (v' hi).elim, v]⟩).elim
    all_goals rfl
  · simp only [if_pos p, if_neg q]
  · simp only [if_neg p, if_pos q]
  · simp only [if_neg p, if_neg q]

def Dead (w : World G) (I : SessionId G) (j : Party G) : Prop := ∃ c a, I.2.1 j = some (.inl c) ∧ w.runs[c]? = some a ∧ a.wait = none
def After (w w' : World G) : Prop := ∀ (c : ℕ) a, w.runs[c]? = some a → a.wait = none → ∃ b, w'.runs[c]? = some b ∧ b.wait = none
theorem Dead.after (h : Dead w I j) (u : After w w') : Dead w' I j :=
  let ⟨c, a, x, y, z⟩ := h; let ⟨b, v⟩ := u c a y z; ⟨c, b, x, v⟩
structure Fair (w : World G) (Λ : PMF (Tabs G)) : Prop where
  fits : ∀ L ∈ Λ.support, Fits w.tables L
  fresh : ∀ I : SessionId G, ∀ j ∈ partiesOf I.1, ¬ Dead w I j → Λ = Λ.bind fun L => (unif (Table G)).map (put I j · L)
theorem Fair.after (h : Fair w Λ) (e : w'.tables = w.tables) (u : After w w') : Fair w' Λ :=
  ⟨e ▸ h.fits, fun I j m d => h.fresh I j m fun x => d (x.after u)⟩
theorem Fair.shown (h : Fair w Λ) (e : w'.tables = w.tables) (u : After w w') (m : j ∈ partiesOf I.1) (d : Dead w' I j) (U : Table G) :
    Fair w' (Λ.map (put I j U)) := by
  refine ⟨fun L x => ?_, fun J i m' d' => ?_⟩
  · obtain ⟨L, y, rfl⟩ := (PMF.mem_support_map_iff ..).1 x
    exact e ▸ (h.fits L y).put U
  · have ne : ¬ (I = J ∧ j = i) := fun q => d' (q.1 ▸ q.2 ▸ d)
    rw [PMF.bind_map]
    refine (congrArg (PMF.map _) (h.fresh J i m' fun x => d' (x.after u))).trans ?_
    rw [PMF.map_bind]
    refine congrArg _ (funext fun L => ?_)
    rw [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun V => put_comm m m' ne U V)
def grown (Λ : PMF (Tabs G)) (I : SessionId G) (T : Table G) : PMF (Tabs G) :=
  Λ.bind fun L => (unif (Table G)).map fun U => (I, pick (Both (partiesOf I.1)) T U) :: L
theorem tab_cons (T : Table G) : tab ((I, T) :: L) J = if J = I then T else tab L J := by
  simp only [tab, List.lookup_cons]
  by_cases h : J = I
  · subst h; simp
  · rw [show (J == I) = false from by simpa using h, if_neg h]
theorem Fits.cons (h : Fits K L) (T U : Table G) : Fits ((I, T) :: K) ((I, pick (Both (partiesOf I.1)) T U) :: L) := by
  refine ⟨congrArg (I :: ·) h.keys, fun J a ha b hb => ?_⟩
  rw [tab_cons, tab_cons]
  split_ifs with e
  · subst e; exact if_pos ⟨ha, hb⟩
  · exact h.same J a ha b hb
theorem Fair.new (h : Fair w Λ) (n : ¬ (w.tables.lookup I).isSome) (T : Table G) :
    Fair (retab w ((I, T) :: w.tables)) (grown Λ I T) := by
  refine ⟨fun L x => ?_, fun J i m d => ?_⟩
  · obtain ⟨L', y, x⟩ := (PMF.mem_support_bind_iff ..).1 x
    obtain ⟨U, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 x
    exact (h.fits L' y).cons T U
  rw [grown, PMF.bind_bind]
  by_cases e : J = I
  · subst e
    refine bind_congr_on fun L y => ?_
    have a : J ∉ L.map (·.1) := fun q => n ((some_iff _ _).2 ((h.fits L y).keys ▸ q))
    rw [PMF.bind_map]
    refine (congrArg (PMF.map _) (pick_law (fun a b => ¬ Row (partiesOf J.1) i a b)).symm).trans ?_
    rw [PMF.map_bind]
    refine congrArg _ (funext fun U => ?_)
    rw [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun V => ?_)
    show _ = put J i V _
    rw [put, List.map_cons, if_pos rfl, ← put, put_absent V a]
    refine congrArg (fun x => (J, x) :: L) (funext fun a => funext fun b => ?_)
    simp only [pick]
    by_cases r : Row (partiesOf J.1) i a b
    · rw [if_neg fun q : Both (partiesOf J.1) a b => r.elim (fun r => r.2 q.2) fun r => r.2 q.1, if_neg (not_not.2 r), if_pos r]
    · rw [if_pos r, if_neg r]
  · refine (congrArg (PMF.bind · _) (h.fresh J i m d)).trans ?_
    rw [PMF.bind_bind]
    refine congrArg _ (funext fun L => ?_)
    rw [PMF.bind_map, PMF.bind_map]
    refine (PMF.bind_comm _ _ fun V U => PMF.pure ((I, pick (Both (partiesOf I.1)) T U) :: put J i V L)).trans (congrArg _ (funext fun U => ?_))
    refine congrArg (PMF.map · _) (funext fun V => ?_)
    show _ = put J i V _
    rw [put, put, List.map_cons, if_neg fun q => e q.symm]
end MoulinMajority.LightSimulator
