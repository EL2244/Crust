import Graupel.Moves.Quantum.Proof.KeyTrueBase
/-! # World true of a host: a point that is written is read through the name of its handle -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} (F : Prims E L kem.CT) (i w : ℕ) {N : Naming L kem}

/-- A point of the tables of a level, with the handle and the offset that are written at it. -/
abbrev Noted (N : Naming L kem) := Spot L kem.CT × Option (N.H × Key)
abbrev Noted.Ans (c : Noted N) : Type := c.1.Ans
instance (c : Noted N) : Nonempty c.Ans := ⟨c.1.law.support_nonempty.some⟩
/-- The point itself, and the name of the handle in its place. -/
def direct (c : Noted N) : Pt (Spot.Ans (L := L) (CT := kem.CT)) c.Ans := ⟨c.1, id⟩
def byName (c : Noted N) : Pt (Two (Cell.Ans (L := L) (kem := kem)) fun _ : N.H => Key) c.Ans :=
  (c.2.bind fun o => (keyed c.1).map fun m => ⟨.inr o.1, fun n => m (xor n o.2)⟩).getD ⟨.inl (.inl c.1), id⟩
def noting (s : State N) (c : Sight N) : Prog (Noted N) Noted.Ans c.Ans :=
  (site w s.v c.2).2 <$> call ((site w s.v c.2).1, (within (i - 1) c.2.1).bind fun _ => c.1.W (site w s.v c.2).1)
theorem keyed_law {z : Spot L kem.CT} {m} (e : keyed z = some m) : Spot.law z = (unif Key).map m := by
  unfold keyed at e
  split at e <;> cases e <;> exact (PMF.map_id _).symm
theorem byName_law (c : Noted N) :
    (Spot.law (direct c).1).map (direct c).2 = (laws Cell.law (fun _ : N.H => unif Key) (byName c).1).map (byName c).2 := by
  obtain ⟨z, _ | o⟩ := c
  · rfl
  have u : (unif Key).map (fun n => xor n o.2) = unif Key := unif_map_equiv (Involutive.toPerm (fun n : Key => xor n o.2) fun n => by
    simp only [Rare.xor_assoc, Rare.xor_self, Rare.xor_zero])
  simp only [byName, direct, Option.bind]
  cases e : keyed z
  · rfl
  · rw [PMF.map_id, keyed_law e, ← u, PMF.map_comp, u]; rfl
/-- Inputs whose value may be written. -/
def Keyish (y : PrfIn kem.CT) : Prop := Paired y ∨ ∃ r p q, y = .stored r p q
theorem Keyish.plain {y : PrfIn kem.CT} (o : Keyish y) : Single y ∧ ¬ Coined y := by
  rcases o with o | ⟨_, _, _, rfl⟩
  · cases y <;> first | exact o.elim | exact ⟨trivial, id⟩
  · exact ⟨trivial, id⟩
/-- What the law on written points gives for the ghosts that Ok holds. -/
def Writes (Ok : Ghost L kem N.H → Prop) : Prop := ∀ γ, Ok γ →
  (∀ z z' η c c', γ.W z = some (η, c) → γ.W z' = some (η, c') → z = z') ∧
  (∀ z, γ.W z ≠ none → (∃ s, z = .own (.inr s) ∧ Steady.Shut (i - 1) (.hk s : Label L kem.CT)) ∨
    ∃ h y, z = cell h y ∧ Steady.Shut (i - 1) h ∧ Keyish y) ∧
  ∀ x v c, Ok (N.plant x v γ c) ∧ ∀ z, (N.plant x v γ c).W z = γ.W z ∨ γ.W z = none ∧
    ∃ h y, z = cell h y ∧ (∀ k, .used h k y true ∉ v.log) ∧ ∀ p ∈ probed v x, p.2.2.input ≠ y
variable {F i w} {Ok : Ghost L kem N.H → Prop} {γ : Ghost L kem N.H} {v : Vault L kem} {r : Option (Label L kem.CT)} {h : Label L kem.CT}
theorem of_within (e : within w r = some h) : r = some h := (Option.filter_eq_some_iff.1 e).1
theorem Writes.apart (a : Writes i Ok) (o : Ok γ) (c c' : Noted N) (e : c.2 = γ.W c.1) (e' : c'.2 = γ.W c'.1)
    (m : (direct c').1 = (direct c).1 ∨ (byName c').1 = (byName c).1) : c' = c := by
  suffices c'.1 = c.1 from Prod.ext this (by rw [e, e', this])
  refine m.elim id fun m => ?_
  obtain ⟨z, _ | ⟨η, d⟩⟩ := c <;> obtain ⟨z', _ | ⟨η', d'⟩⟩ := c' <;> simp only [byName, Option.bind] at m
  · cases m; rfl
  · cases u : keyed z' <;> rw [u] at m <;> cases m; rfl
  · cases u : keyed z <;> rw [u] at m <;> cases m; rfl
  · cases u : keyed z <;> cases u' : keyed z' <;> rw [u, u'] at m <;> cases m
    exacts [rfl, (a γ o).1 _ _ _ _ _ e'.symm e.symm]
theorem Writes.called (a : Writes i Ok) (o : Ok γ) {g s ρ c} (m : c ∈ asked g (noting i w (N := N) s (γ, ρ))) :
    c.1 = (site w s.v ρ).1 ∧ c.2 = γ.W c.1 := by
  rw [noting, asked_map, asked_call, List.mem_singleton] at m
  subst m
  refine ⟨rfl, ?_⟩
  rcases e : within (i - 1) ρ.1 with _ | h
  swap; · rfl
  by_contra n
  rcases (a γ o).2.1 _ (Ne.symm n) with ⟨b, z, u⟩ | ⟨h, y, z, u, -⟩
  · exact absurd (Option.filter_eq_none_iff.1 e _ (of_within (spot_coin z))) (by simpa using u)
  · exact absurd (Option.filter_eq_none_iff.1 e _ (of_within (spot_cell z).1)) (by simpa using u)
theorem claimed {g : Val L kem} {x k y} (m : (some h, k, y) ∈ raws F v x) (o : Keyish y) : ∃ k', .used h k' y true ∈ (turn F g x v).2.log := by
  have shown (e : v.shown k y = some h) : ∃ k', .used h k' y true ∈ (turn F g x v).2.log := by
    obtain ⟨-, y', t, u⟩ := shown_spec e
    exact ⟨k, turn_log .. ▸ List.mem_append_right _ (o.plain.1.eq t ▸ u)⟩
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _ <;> simp only [raws, List.mem_map, List.mem_singleton, List.not_mem_nil] at m
  · obtain ⟨⟨u, k', y'⟩, j, e₀⟩ := m
    obtain ⟨e, rfl, rfl⟩ : aim v s u k' y' = some h ∧ k' = k ∧ y' = y := by simpa [seen] using e₀
    by_cases z : ∃ h' ∈ v.label s u, v.Hidden h'
    · obtain ⟨h', z, z'⟩ := z
      cases (aim_shut z z').symm.trans e
      refine ⟨k', turn_log .. ▸ List.mem_append_left _ (news_key .. ▸ List.mem_append_right _ (List.mem_flatMap.2 ⟨_, firsts_sub F g v s x j, ?_⟩))⟩
      exact marks_shut z z' o.plain.2 ▸ List.mem_singleton_self _
    · exact shown ((aim_open fun h' j j' => z ⟨h', j, j'⟩).symm.trans e)
  · obtain ⟨e, rfl, rfl⟩ := by simpa using m
    exact shown e.symm
theorem asked_stores {g : Val L kem} {x ρ} (m : ρ ∈ asked g (stores F raw x v)) : ρ ∈ raws F v x ∨ Coined ρ.2.2 := by
  by_cases o : ∀ s ek y, x = .key s ek y → ¬ Keeps y
  · exact .inl (asked_plain F g v o ▸ m)
  simp only [not_forall, not_not] at o
  obtain ⟨s, ek, y, rfl, o⟩ := o
  cases y <;> try exact o.elim
  obtain ⟨p, -, u, e⟩ := keep_split F v s ek _ _ _ _ _
  rw [e, asked_bind, asked_map, (eval_prf ..).2] at m
  exact (List.mem_append.1 m).symm.imp ((u g).2 _) fun m => by cases List.mem_singleton.1 m; trivial
/-- Each point that was read carries what is written at it now, and a point that may be written is read only if it is claimed. -/
def Kept (v : Vault L kem) (γ : Ghost L kem N.H) (c : Noted N) : Prop :=
  c.2 = γ.W c.1 ∧ ∀ h y, c.1 = cell h y → Keyish y → ∃ k, .used h k y true ∈ v.log
theorem Writes.det (a : Writes i Ok) (p : Guest L kem α) (s : State N) (t : Tab Noted.Ans) (o : Ok s.γ) (j : ∀ c, t c ≠ none → Kept s.v s.γ c) :
    Det direct byName Eq (p.serve (plainly F i (noting i w)) s) t := by
  induction p generalizing s t with
  | ret b => rfl
  | draw q k ih => exact fun b _ => ih b s t o j
  | ask c k ih =>
    have nd (s : State N) (c) : NoDraw (noting i w s c) := noDraw_map _ (noDraw_call _)
    have look (p : Key × PrfIn kem.CT) (k : p.2.Ans → Guest L kem α)
        (ih : ∀ y s t, Ok s.γ → (∀ c, t c ≠ none → Kept s.v s.γ c) → Det direct byName Eq ((k y).serve (plainly F i (noting i w)) s) t) :
        Det direct byName Eq (noting i w s (s.γ, s.v.shown p.1 p.2, p) >>= fun y => (k y).serve (plainly F i (noting i w)) s) t := by
      refine det_bind (nd _ _) (fun c => c.2 = s.γ.W c.1) (a.apart o) (fun c n => (j c n).1) fun g _ => ⟨fun c m => (a.called o m).2, fun t' u _ => ?_⟩
      refine ih _ s t' o fun c n => (u c n).elim (j c) fun m => ⟨(a.called o m).2, fun h y e z => ?_⟩
      obtain ⟨q, rfl⟩ := spot_cell ((a.called o m).1.symm.trans e)
      obtain ⟨-, y', e', m'⟩ := shown_spec (of_within q)
      exact ⟨_, z.plain.1.eq e' ▸ m'⟩
    rcases c with (_ | x) | p | p
    · exact ih _ s t o j
    swap; · exact (bind_map_left ..).symm.subst (motive := (Det _ _ _ · t)) (look p k ih)
    swap; · exact (bind_map_left ..).symm.subst (motive := (Det _ _ _ · t)) (look p k ih)
    have e : (Prog.ask (Hide.Call.send (.inr x)) k).serve (plainly F i (noting i w)) s =
        (probe s.v x).via (fun ρ => noting i w s (s.γ, ρ)) >>= fun c => (stores F raw x s.v).via (fun ρ => noting i w s (N.plant x s.v s.γ c, ρ)) >>= fun r =>
          (k r.1).serve (plainly F i (noting i w)) (s.after F i x (N.plant x s.v s.γ c) r) := by
      simp only [Prog.serve, plainly, code, ← bind_eq, Common.via_bind, Common.via_map, via_via, via_call, LawfulMonad.bind_assoc, bind_map_left]
    have pr {g} {c : Noted N} (m : c ∈ asked g ((probe s.v x).via fun ρ => noting i w s (s.γ, ρ))) :
        c.2 = s.γ.W c.1 ∧ ∃ p ∈ probed s.v x, c.1 = (site w s.v (p.1, p.2.1, p.2.2.input)).1 := by
      obtain ⟨ρ, m, m'⟩ := mem_asked_via m
      unfold probe at m
      cases u : probed s.v x <;> rw [u] at m
      · cases m
      · cases List.mem_singleton.1 m; exact ⟨(a.called o m').2, _, rfl, (a.called o m').1⟩
    rw [e]
    refine det_bind (noDraw_via (noDraw_probe ..) fun _ => nd _ _) (fun c => c.2 = s.γ.W c.1) (a.apart o) (fun c n => (j c n).1)
      fun g _ => ⟨fun c m => (pr m).1, fun t' u _ => ?_⟩
    generalize eval g _ = b
    obtain ⟨o', new⟩ := (a _ o).2.2 x s.v b
    have old (c) (n : t' c ≠ none) : c.2 = (N.plant x s.v s.γ b).W c.1 := by
      have z : c.2 = s.γ.W c.1 := (u c n).elim (fun n => (j c n).1) fun m => (pr m).1
      rcases new c.1 with y | ⟨y, h, y', e, fresh, other⟩
      · exact z.trans y.symm
      by_contra ne
      rcases (a _ o').2.1 c.1 (fun q => ne ((z.trans y).trans q.symm)) with ⟨_, q, -⟩ | ⟨_, _, q, -, key⟩ <;> cases e.symm.trans q
      rcases u c n with n | m
      · obtain ⟨k, q⟩ := (j c n).2 _ _ e key; exact fresh k q
      · obtain ⟨-, p, q, q'⟩ := pr m; exact other p q (spot_cell (q'.symm.trans e)).2
    refine det_bind (noDraw_via (noDraw_stores ..) fun _ => nd _ _) (fun c => c.2 = (N.plant x s.v s.γ b).W c.1) (a.apart o') old
      fun g' _ => ⟨fun c m => ?_, fun t'' u' _ => ?_⟩
    · obtain ⟨ρ, -, m⟩ := mem_asked_via m; exact (a.called o' m).2
    rw [eval_via, eval_stores]
    refine ih _ _ t'' o' fun c n => ?_
    have raw' {ρ h y} (m : ρ ∈ raws F s.v x) (q : (site w s.v ρ).1 = cell h y) (key : Keyish y) (G : Val L kem) :
        ∃ k, .used h k y true ∈ (turn F G x s.v).2.log := by
      obtain ⟨r, k, y'⟩ := ρ
      obtain ⟨q', rfl⟩ := spot_cell q
      obtain rfl : r = some h := of_within q'
      exact claimed m key
    rcases u' c n with n | m
    · refine ⟨old c n, fun h y e key => (u c n).elim (fun n => ?_) fun m => ?_⟩
      · exact ((j c n).2 h y e key).imp fun _ q => turn_log .. ▸ List.mem_append_right _ q
      · obtain ⟨-, p, q, q'⟩ := pr m; exact raw' (probed_raw F q) (q'.symm.trans e) key _
    · obtain ⟨ρ, m, m'⟩ := mem_asked_via m
      refine ⟨(a.called o' m').2, fun h y e key => ?_⟩
      have q := (a.called o' m').1.symm.trans e
      exact (asked_stores m).elim (fun m => raw' m q key _) fun z => absurd ((spot_cell q).2 ▸ z) key.plain.2
end Graupel.Reshare.Moves.Named
