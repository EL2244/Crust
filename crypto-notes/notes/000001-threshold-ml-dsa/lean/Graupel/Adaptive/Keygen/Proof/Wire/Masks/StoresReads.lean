import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Stop
/-! # The layer hides the secrets of h: what the last step of a party reads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View honest)
open Graupel.Keygen.Links (Tools Seat Order Steps Peer Part among prim)
open Graupel.Keygen.Links.Trim (Near Calm)
open MoulinUnaided (shareBits)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {e : Spare} {P : Stand} {C : Finset Party} {α β : Type}

/-! ## Loops -/
section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each pass of a loop gives a fact that the other passes keep. -/
theorem each_post {H : (x : Q) → σ → PMF (R x × σ)} : ∀ {n : ℕ} {f : Fin n → Prog Q R α} (Post : Fin n → α → σ → Prop),
    (∀ j s, ∀ r ∈ (lawWith H (f j) s).support, Post j r.1 r.2) →
    (∀ j j', j ≠ j' → ∀ a s, Post j a s → ∀ r ∈ (lawWith H (f j') s).support, Post j a r.2) →
    ∀ s, ∀ r ∈ (lawWith H (each n f) s).support, ∀ j, Post j (r.1 j) r.2
  | 0, _, _, _, _, _, _, _, j => j.elim0
  | n + 1, f, Post, step, keep, s, r, hr, j => by
    have stays : ∀ {m : ℕ} (g : Fin m → Prog Q R α) (I : σ → Prop), (∀ j s, I s → ∀ r ∈ (lawWith H (g j) s).support, I r.2) →
        ∀ s, I s → ∀ r ∈ (lawWith H (each m g) s).support, I r.2 := by
      intro m
      induction m with
      | zero => intro g I _ s hs r hr; rw [mem_lawWith_pure.1 hr]; exact hs
      | succ m ih =>
        intro g I hg s hs r hr
        rw [each_succ] at hr
        obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
        rw [mem_lawWith_pure.1 hr]
        exact ih _ I (fun j => hg j.succ) _ (hg 0 s hs a ha) b hb
    rw [each_succ] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    refine Fin.cases ?_ (fun j => ?_) j
    · exact stays _ (Post 0 a.1) (fun j s => keep 0 j.succ (Fin.succ_ne_zero j).symm a.1 s) _ (step 0 s a ha) b hb
    · exact each_post (fun j => Post j.succ) (fun j => step j.succ)
        (fun j j' ne => keep j.succ j'.succ fun u => ne (Fin.succ_injective _ u)) _ b hb j
/-- A loop whose passes leave the state of the host alone. -/
theorem serve_each {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (w : σ) : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {g : Fin n → Prog Q' R' α},
    (∀ j, (f j).serve H w = (·, w) <$> g j) → (each n f).serve H w = (·, w) <$> each n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, e => by
    rw [each_succ, each_succ, serve_seq, e 0, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [serve_seq, serve_each w fun j => e j.succ, bind_map_left, _root_.map_bind]
    rfl
end

/-! ## Stored keys -/
variable (C e) in
/-- The stored key of i with j, if j has fallen. -/
def look (w : Vault Λ) (i j : Party) (s : Λ.Name) : Base Λ Key :=
  if j ∈ C then (·.2.2) <$> note (.fill (w.cell i j s) (e.named (min i j, max i j))) else pure 0
variable (C P) in
def pick (i j : Party) (κ : Key) : Key := if j ∈ C then κ else P.keys (min i j, max i j)
theorem guarded_stored (w : Vault Λ) (i j s) : (guarded N h call C e P (.inr (.stored i j s)) w : Base Λ _) =
    (fun κ => (pick P C i j κ, w)) <$> look e C w i j s := by
  simp only [guarded, look, pick]
  by_cases b : j ∈ C
  · simp only [b, if_true, Functor.map_map]
  · simp only [b, if_false, map_pure]
theorem reads_look (w : Vault Λ) (i j s) : Calm Reads (look e C w i j s) := calm_ite (calm_map _ (Near.call trivial)) trivial
variable (C) in
/-- The key κ was read for a fallen peer. -/
def Looked (w : Vault Λ) (n : Notes Λ) (i j : Party) (s : Λ.Name) (κ : Key) : Prop :=
  j ∈ C → ∃ y, n (.inr (.inl (w.cell i j s))) = some y ∧ κ = y.2.2
theorem Looked.holds {w : Vault Λ} {n n' i j s κ} (grows : ∀ z y, n z = some y → n' z = some y) (o : Looked C w n i j s κ) :
    Looked C w n' i j s κ := fun m => let ⟨y, a, b⟩ := o m; ⟨y, grows _ _ a, b⟩
theorem look_post (w : Vault Λ) (i j s t) : ∀ r ∈ (lawWith tables (look e C w i j s) t).support, Looked C w r.2.2 i j s r.1 := by
  intro r hr m
  rw [look, if_pos m] at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  rw [law_fill, PMF.mem_support_pure_iff] at hy
  subst hy
  exact ⟨_, by dsimp only; rw [update_self], rfl⟩
theorem looks_post (p : Party → Prop) (w : Vault Λ) (i s t) : ∀ r ∈ (lawWith tables (among p fun j => look e C w i j s) t).support,
    ∀ j, (p j → Looked C w r.2.2 i j s (r.1 j)) ∧ (¬ p j → r.1 j = 0) := by
  refine each_post (fun j κ (t : Answers × Notes Λ) => (p j → Looked C w t.2 i j s κ) ∧ (¬ p j → κ = 0)) (fun j t r hr => ?_)
    (fun j j' _ κ t o r hr => ⟨fun m => (o.1 m).holds (holds_law (calm_ite (reads_look ..) (Near.pure trivial)) t r hr).2, o.2⟩) t
  split_ifs at hr with m
  · exact ⟨fun _ => look_post w i j s t r hr, absurd m⟩
  · rw [mem_lawWith_pure.1 hr]; exact ⟨(absurd · m), fun _ => rfl⟩
theorem reads_looks (p : Party → Prop) (w : Vault Λ) (i s) : Calm Reads (among p fun j => look e C w i j s) :=
  Near.each fun _ => calm_ite (reads_look ..) trivial
theorem serve_stored (p : Party → Prop) (w : Vault Λ) (i s) : ((among p fun j => prim (.stored i j s)).serve (guarded N h call C e P) w : Base Λ _) =
    (fun f => (fun j => if p j then pick P C i j (f j) else 0, w)) <$> among p fun j => look e C w i j s := by
  refine (serve_each w (g := fun j => (fun κ => if p j then pick P C i j κ else 0) <$> if p j then look e C w i j s else pure 0)
    fun j => ?_).trans (by rw [each_map, Functor.map_map]; rfl)
  split_ifs
  · rw [Functor.map_map]; exact (serve_call ..).trans (guarded_stored ..)
  · rfl
/-- The keys that the first store names. -/
theorem keys_eq (k : Desk Λ) : (k.keys N h e call : Base Λ _) = (fun y q => y q.1 q.2 + y q.2 q.1) <$> each 128 fun i =>
    among (fun j => i ∈ honest N k.fallen ∧ j ∈ k.fallen ∧ j.val < N) fun j => look e k.fallen k.vault i j (k.seats i).hist.1 := by
  refine congrArg (_ <$> each 128 ·) (funext fun i => congrArg (each 128) (funext fun j => ?_))
  dsimp only
  split_ifs with m
  swap; · rfl
  erw [guarded_stored, Functor.map_map]
  simp only [pick, m.2.1, if_true]
  exact id_map _
theorem keys_post (k : Desk Λ) (t) : ∀ r ∈ (lawWith tables (k.keys N h e call) t).support, ∀ i ∈ honest N k.fallen, ∀ j ∈ k.fallen, j.val < N →
    Looked k.fallen k.vault r.2.2 i j (k.seats i).hist.1 (r.1 (min i j, max i j)) := by
  intro r hr i hi j hj lt
  rw [keys_eq] at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  have all := each_post (fun i (f : Party → Key) (t : Answers × Notes Λ) => ∀ j, (i ∈ honest N k.fallen ∧ j ∈ k.fallen ∧ j.val < N →
    Looked k.fallen k.vault t.2 i j (k.seats i).hist.1 (f j)) ∧ (¬ (i ∈ honest N k.fallen ∧ j ∈ k.fallen ∧ j.val < N) → f j = 0))
    (fun i t => looks_post _ _ _ _ t)
    (fun i i' _ f t o r hr j => ⟨fun m => ((o j).1 m).holds (holds_law (reads_looks ..) t r hr).2, (o j).2⟩) t y hy
  have a := (all i j).1 ⟨hi, hj, lt⟩; have b := (all j i).2 fun m => (mem_honest.1 m.1).2 hj
  dsimp only
  rcases le_total i j with u | u
  · rw [min_eq_left u, max_eq_right u, b, add_zero]; exact a
  · rw [min_eq_right u, max_eq_left u, b, zero_add]; exact a

/-! ## Openings -/
theorem guarded_hash (w : Vault Λ) (x) : (guarded N h call C e P (.inr (.G x)) w : Base Λ _) =
    (fun y => (y, { w with opened := update w.opened x.2.1 y })) <$> note (.read (.inl x)) := rfl
/-- If the tests on the openings pass, the values of G are in the table and the opened values sum to 0. -/
theorem hear_post (a : Seat Λ) (tags r) (w : Vault Λ) (t) :
    ∀ u ∈ (lawWith tables ((a.hear N tags (.openings r)).serve (guarded N h call C e P) w) t).support, u.1.1 → r a.me = a.opening ∧
      (∀ j : Party, j.val < N → u.2.2 (.inl (Λ.sid a.hist.1, j, r j)) = some (u.1.2.opened j)) ∧
      ∑ j : Party with j.val < N, (partialInv shareBits ((a.vows j).2 - (u.1.2.opened j).2)).getD 0 = 0 := by
  intro u hu ok
  rw [Seat.hear, serve_seq] at hu
  obtain ⟨x, -, hu⟩ := mem_lawWith_seq.1 hu
  rw [serve_seq] at hu
  obtain ⟨y, hy, hu⟩ := mem_lawWith_seq.1 hu
  rw [mem_lawWith_pure.1 hu] at ok ⊢
  have hy' : (y.1.1, y.1.2, y.2) ∈ (lawWith (under tables (guarded N h call C e P))
      (each 128 fun j => if j.val < N then a.opened j (r j) else pure (some 0)) (x.1.2, x.2)).support := by
    rw [lawWith_serve] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact hz
  have one (j : Party) (s : Vault Λ × Answers × Notes Λ) : ∀ z ∈ (lawWith (under tables (guarded N h call C e P)) (a.opened j (r j)) s).support,
      ∃ v, z = (if v.1 = (a.vows j).1 then partialInv shareBits ((a.vows j).2 - v.2) else none,
        { s.1 with opened := update s.1.opened j v }, s.2.1, update s.2.2 (.inl (Λ.sid a.hist.1, j, r j)) (some v)) := fun z hz => by
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hz
    obtain ⟨v', hv', rfl⟩ := (PMF.mem_support_map_iff ..).1
      ((lawWith_call (under tables (guarded N h call C e P)) (.inr (.G (Λ.sid a.hist.1, j, r j))) s) ▸ hv :)
    rw [guarded_hash] at hv'
    obtain ⟨v'', hv'', rfl⟩ := mem_lawWith_map.1 hv'
    exact ⟨v''.1, by rw [(mem_read hv'').1]⟩
  have all := each_post (fun (j : Party) (o : Option Moulin.F) (s : Vault Λ × Answers × Notes Λ) => if j.val < N then
      s.2.2 (.inl (Λ.sid a.hist.1, j, r j)) = some (s.1.opened j) ∧
        ∀ v ∈ o, partialInv shareBits ((a.vows j).2 - (s.1.opened j).2) = some v else o = some 0)
    (fun j s z hz => by
      split_ifs at hz ⊢
      · obtain ⟨v, rfl⟩ := one j s z hz
        simp only [update_self, true_and]
        split_ifs; exacts [fun _ => id, nofun]
      · rw [mem_lawWith_pure.1 hz])
    (fun j j' ne o s q z hz => by
      split_ifs at q hz ⊢
      · obtain ⟨v, rfl⟩ := one j' s z hz
        dsimp only
        rwa [update_of_ne ne, update_of_ne fun m => ne (congrArg (·.2.1) (Sum.inl.inj m))]
      · rwa [mem_lawWith_pure.1 hz]
      all_goals exact q) _ _ hy'
  obtain ⟨own, -, some', sum⟩ := ok
  refine ⟨own, fun j lt => ((if_pos lt).mp (all j)).1, ?_⟩
  rw [← sum, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  have q := all j
  split_ifs at q ⊢
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (some' j)
    rw [q.2 v hv]; exact (congrArg (·.getD 0) hv).symm
  · exact (congrArg (·.getD 0) q).symm
end Graupel.Adaptive.Keygen.Wire.Hide
