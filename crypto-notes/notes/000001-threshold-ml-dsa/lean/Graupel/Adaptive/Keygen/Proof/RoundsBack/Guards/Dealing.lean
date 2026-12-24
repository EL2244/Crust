import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Deal
/-! # Part (b) on real messages, the points and the commitment of h: the calls of round 24 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow Part Lines Coins Peer Hosting Exact Message prim among less used)
open Wire (Spare Stand Vault Store Secret Notes Note note noting reading caller turned guarded)
open Wire.Guard (Hashes Tags TagsBut Prints Heard Dealing dealCell dealValue sent stopped bind_on seq_on map_on each_on route outs Upto Made
  Next Moved Turned)
open Back.Gather (Low known inCell)
open Plays (mem_honest)
open scoped ENNReal
open Graupel.Keygen.Whole.Order (Takes)
open Wire.Guard (leaves_keep inside_stream turned_snd after_vows)
open Wire.Guard.Deal (among_count turned_off peer_of_follows said_back dealing speak_deal cellAt valueAt dealing_cell dealing_one)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {k : Wire.Desk Λ} {B : Option (Finset Party)} {i j : Party} {C : Finset Party}
namespace Dealer

/-! ## An uploader other than h deals -/
theorem deals_other (keep : Retains U) {α : Type} {V : Vault Λ} {x : Ground Λ U} {z s f} {u : _ → _ → _ → α} (ne : i ≠ h) (q : z.2 = x.1)
    (a : ∀ c, Free h k c → x.2.2.1 c = z.1 (.inr c)) :
    Exact (fun r r' => Still P (Free h k) V x z r r' ∧ ∃ t s c, r.1 = u t s c)
      (lawWith (storeL h U P o e S C) (dealing T N i s f u) (V.store, x)) (lawWith (storeR h U P e S C) (dealing T N i s f u) (V, z)) := by
  refine seq_exact (plain_on keep (A := Free h k) (c := .errors i s) rfl (if_neg ne) ⟨⟨ne, nofun⟩, fun _ => trivial⟩ (leaves_keep _) rfl q a) ?_
  rintro ⟨t, w₁, x₁⟩ ⟨_, V₁, z₁⟩ ⟨rfl, l₁, l₂, q₁⟩
  dsimp only at l₁ l₂ q₁ ⊢
  subst w₁ V₁
  have s₁ c m := q₁.gains.same (a c m)
  refine seq_exact (among_on (A := Free h k) q₁.gains.below.1 s₁ fun j _ _ m q a => plain_on keep (c := .point i j true s)
    (if_neg fun c => ne c.1) ?_ (Wire.Guard.Inside.map (inside_stream _ _ _ _ (free_flow _ _ (.inl ⟨_, _, rfl⟩) (.inl ne)))) (leaves_keep _) rfl q a) ?_
  · rw [guarded, if_neg (by simp), if_neg fun c => ne c.1]
    exact (congrArg (· <$> _) (funext fun _ => by rw [if_neg fun c => ne c.1]; rfl)).trans (id_map _)
  rintro ⟨g, w₂, x₂⟩ ⟨_, V₂, z₂⟩ ⟨rfl, l₁, l₂, q₂⟩
  dsimp only at l₁ l₂ q₂ ⊢
  subst w₂ V₂
  refine seq_exact (among_on (A := Free h k) q₂.gains.below.1 (fun c m => q₂.gains.same (s₁ c m)) fun j _ _ m q a =>
    plain_on keep (c := .encrypt i j s _) (if_neg fun c => ne c.1) (if_pos ne)
      (Wire.Guard.Inside.map (inside_stream _ _ _ _ (free_flow _ _ (.inr ⟨_, _, rfl⟩) (.inl ne)))) (leaves_keep _) rfl q a) ?_
  rintro ⟨c, w₃, x₃⟩ ⟨_, V₃, z₃⟩ ⟨rfl, l₁, l₂, q₃⟩
  exact .pure ⟨⟨rfl, l₁, l₂, (q₁.trans q₂).trans q₃⟩, _, _, _, rfl⟩

/-! ## Party h deals -/
/-- The table of the parts gains the value u at the cell c, and party j is named. -/
structure Put (c : Secret Λ) (u : Value Λ c) (j : Party) (x x' : Ground Λ U) : Prop where
  rest : x'.1 = x.1 ∧ x'.2.1 = x.2.1
  self : x'.2.2.1 c = some u
  other : ∀ c', c' ≠ c → x'.2.2.1 c' = x.2.2.1 c'
  used : ∀ m, m ≠ j → x'.2.2.2 m = x.2.2.2 m
theorem read_new {x : Ground Λ U} {c : Secret Λ} (q : Lines ≃ Value Λ c) (m : x.2.2.1 c = none) (m' : ¬ x.2.2.2 j) :
    ∃ x', pieces h U e S (.inr (.inr (.read ⟨c, some ⟨j, q⟩⟩))) x = .pure (q (values (T := T) (N := N) h e S j), x') ∧
      Put c (q (values (T := T) (N := N) h e S j)) j x x' := by
  rw [pieces_read]
  unfold Keygen.Links.Plant.planted
  simp only [m, if_neg m', PMF.pure_map]
  refine ⟨_, rfl, ⟨rfl, rfl⟩, ?_, fun _ l => ?_, fun _ l => ?_⟩ <;> dsimp only
  exacts [put_self .., put_ne l, put_ne l]
variable (h P e k B) in
/-- The relation while h deals on the history s, from the answers t on. It has dealt to the parties of D. -/
structure Loose (t : Answers) (s : Λ.Hist) (n : ℕ) (D : Party → Prop) (x : Ground Λ U) (V : Vault Λ) (z : Tables Λ U) : Prop where
  vault : V.store = k.vault.store ∧ V.pad = k.vault.pad
  below : z.2 = x.1
  fell : k.fallen = U.fallen x.1.2
  grows : ∀ c u, t c = some u → fixed P x.1 c = some u
  hashes : ∀ c, z.1 (.inl c) = x.2.1.1 c
  size : {c | x.2.1.1 c ≠ none}.encard ≤ n
  tags : TagsBut k (Wire.Guard.Tested k h) x.2.2.1
  prints : Prints N h k B x.2.1.1 x.2.1.2
  same : ∀ c, ¬ Apart h k c → x.2.2.1 c = z.1 (.inr c)
  blind : ∀ j ∉ k.fallen, ∀ c, Dealing h j c → ¬ Wire.Shown k.fallen (.inl c) → z.1 (.inr (.inl c)) = none
  deals : ∀ j ∉ k.fallen, (¬ D j → ¬ x.2.2.2 j) ∧
    ∀ c, Dealing h j c → x.2.2.1 (.inl c) = if D j ∧ c = cellAt T N h k s j then some (valueAt T N h e V j) else none
  given : ∀ j ∈ follows T N h, j ∈ k.fallen → D j →
    ∃ u, x.2.2.1 (.inl (turned (k.vault.store.2 h) (cellAt T N h k s j))) = some u ∧ u.2.1 = V.given j
section
variable {t : Answers} {s : Λ.Hist} {n : ℕ} {D D' : Party → Prop} {x x' : Ground Λ U} {V : Vault Λ} {z z' : Tables Λ U}
theorem Loose.congr (c : Loose h P e k B t s n D x V z) (l : ∀ j, j ∉ k.fallen ∨ j ∈ follows T N h → (D' j ↔ D j)) :
    Loose h P e k B t s n D' x V z :=
  { c with deals := fun j m => by rw [l j (.inl m)]; exact c.deals j m, given := fun j m m' u => c.given j m m' ((l j (.inr m)).1 u) }
/-- A call toward the fallen party j, after which the store of the layer notes u. -/
theorem Loose.quiet (c : Loose h P e k B t s n D x V z) (q : Quiet P (Free h k) x x' z z') (m : j ∈ k.fallen) (u)
    (l : ∀ i, i ≠ j → (D' i ↔ D i)) (new : j ∈ follows T N h →
      ∃ v, x'.2.2.1 (.inl (turned (k.vault.store.2 h) (cellAt T N h k s j))) = some v ∧ v.2.1 = u) :
    Loose h P e k B t s n D' x' { V with given := update V.given j u } z' := by
  have off {c} (m : Apart h k c) := q.gains.off fun u => u.1 m
  refine ⟨c.vault, q.gains.below.1, c.fell.trans q.gains.below.2.2.symm, fun a u l => q.gains.below.2.1 a u (c.grows a u l),
    fun a => (q.right a).trans ((c.hashes a).trans (congrFun q.left a).symm), q.left ▸ c.size,
    tags_gain c.tags q.gains fun _ _ _ _ _ l => (l.2 _ _ _ _ _ rfl).elim, q.left ▸ q.gains.vowed ▸ c.prints, fun a l => q.gains.same (c.same a l),
    fun i l a l' l'' => (off (c := .inl a) ⟨i, l, l'⟩).2.trans (c.blind i l a l' l''), fun i mi => ?_, fun i f mi di => ?_⟩
  · have ne : i ≠ j := by rintro rfl; exact mi m
    rw [l i ne]
    refine ⟨q.gains.used ▸ (c.deals i mi).1, fun a l' => ?_⟩
    rw [(off (c := .inl a) ⟨i, mi, l'⟩).1, (c.deals i mi).2 a l', valueAt, valueAt]
    dsimp only
    rw [update_of_ne ne]
  · dsimp only
    by_cases ne : i = j
    · subst ne; rw [update_self]; exact new f
    · rw [update_of_ne ne]; exact (c.given i f mi ((l i ne).1 di)).imp fun _ v => ⟨q.gains.keeps v.1, v.2⟩
/-- The point for the honest party j is dealt, and the store of the layer notes u. -/
theorem Loose.deal {u} (c : Loose h P e k B t s n D x V z) (m : j ∉ k.fallen)
    (q : Put (.inl (cellAt T N h k s j)) (valueAt T N h e { V with given := update V.given j u } j) j x x')
    (l : ∀ i, D' i ↔ D i ∨ i = j) : Loose h P e k B t s n D' x' { V with given := update V.given j u } z := by
  have apart : Apart h k (.inl (cellAt T N h k s j)) := ⟨j, m, dealing_cell⟩
  refine ⟨c.vault, q.rest.1 ▸ c.below, q.rest.1 ▸ c.fell, q.rest.1 ▸ c.grows, q.rest.2 ▸ c.hashes, q.rest.2 ▸ c.size,
    fun n i j' a d v w l => c.tags n i j' a d v w fun u => l ((q.other _ fun u => tag_free (h := h) (k := k) (by rw [u]; exact apart)).trans u), q.rest.2 ▸ c.prints,
    fun a l => (q.other a (by rintro rfl; exact l apart)).trans (c.same a l), c.blind, fun i mi => ?_, fun i f mi di => ?_⟩
  · by_cases a : i = j
    · subst a
      refine ⟨fun l' => (l' ((l i).2 (.inr rfl))).elim, fun g l' => ?_⟩
      by_cases a : g = cellAt T N h k s i
      · rw [if_pos ⟨(l i).2 (.inr rfl), a⟩, a]; exact q.self
      · rw [if_neg fun u => a u.2, q.other _ fun u => a (Sum.inl.inj u), (c.deals i mi).2 g l', if_neg fun u => a u.2]
    · refine ⟨fun l' => q.used _ a ▸ (c.deals i mi).1 fun u => l' ((l i).2 (.inl u)), fun g l' => ?_⟩
      rw [q.other (.inl g) fun u => a (dealing_one l' (by rw [Sum.inl.inj u]; exact dealing_cell)), (c.deals i mi).2 g l', l i, or_iff_left a,
        valueAt, valueAt]
      dsimp only
      rw [update_of_ne a]
  · have a : i ≠ j := by rintro rfl; exact m mi
    dsimp only
    rw [update_of_ne a, q.other _ fun u => a ?_]
    · exact c.given i f mi (((l i).1 di).resolve_right a)
    · have := congrArg (·.2.2.1) (Sum.inl.inj u)
      simp only [turned_snd] at this
      exact this
theorem Loose.unread (c : Loose h P e k B t s n D x V z) (m : j ∉ k.fallen) (l : ¬ D j) :
    x.2.2.1 (.inl (cellAt T N h k s j)) = none ∧ ¬ x.2.2.2 j :=
  ⟨((c.deals j m).2 _ dealing_cell).trans (if_neg fun u => l u.1), (c.deals j m).1 l⟩
/-- A call that reads one free cell in both games, where the store of the layer notes the point f for party j. -/
theorem noted_on {c : Keygen.Links.Prim Λ} {inp} {g : Lines → c.Ans} {f : c.Ans → Point}
    (l : (laying h P o e C (.inr c) V.store : Pieces Λ T N F _) = real P C c V.store)
    (r : guarded N h (relay T N F P) C e S (.inr c) V = (fun r => (r.1, { r.2 with given := update V.given j (f r.1) })) <$>
      V.real N (relay T N F P) C (.inr c))
    (m : Ring.answer N ∅ c V.store.1 = (fun u => (g u, V.store.1)) <$> V.store.1.stream ∅ h j inp) (who : caller c = h)
    (out : outs C V.store.2 c = V.store.2) (q : z.2 = x.1) {a} (cell : a = turned (V.store.2 h) ((V.store.1.names h j, min h j, max h j), inp))
    (free : Free h k (.inl a)) (same : x.2.2.1 (.inl a) = z.1 (.inr (.inl a))) :
    Exact (fun r r' => r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2.1 = { V with given := update V.given j (f r.1) } ∧ Quiet P (Free h k) x r.2.2 z r'.2.2 ∧
        ∃ v, r.2.2.2.2.1 (.inl a) = some v ∧ g v = r.1)
      (lawWith (storeL h U P o e S C) (prim c) (V.store, x)) (lawWith (storeR h U P e S C) (prim c) (V, z)) := by
  refine call_on (c := .inr c) ?_
  have right : V.real N (relay T N F P) C (.inr c) = (fun u : Lines => (g u, V)) <$> note (.read (.inr (.inl a))) := by
    rw [Vault.real, Wire.Guard.running_prim, m, who, out, Ring.stream, if_neg (notMem_empty _), cell]
    rfl
  rw [l, r, real_read m who out, right, ← cell, Functor.map_map]
  refine map_on ?_
  rw [law_readAt, note, lawWith_call]
  exact (read_same (P := P) _ q same).imp fun u _ u' _ ⟨m₁, m₂, m₃⟩ =>
    ⟨by rw [m₁], rfl, by rw [m₁], m₂.mono fun _ l => l ▸ free, _, m₃, rfl⟩
end
theorem deals_own {α : Type} {t s n} {x : Ground Λ U} {V z f} {u : _ → _ → _ → α} (kept : S.keep) (out : k.vault.store.2 h ⊆ k.fallen)
    (c : Loose h P e k B t s n (fun _ => False) x V z) {g : Coins} (new : x.2.2.1 (.inr (.errors s.1 h s)) = some g) (tape : g.2.1 = S.errors) :
    Exact (fun r r' => r.1 = r'.1 ∧ (∃ t s c, r.1 = u t s c) ∧ r.2.1 = k.vault.store ∧ Loose h P e k B t s n (Peer N h) r.2.2 r'.2.1 r'.2.2)
      (lawWith (storeL h U P o e S k.fallen) (dealing T N h s f u) (k.vault.store, x))
      (lawWith (storeR h U P e S k.fallen) (dealing T N h s f u) (V, z)) := by
  let Inv (D : ℕ → Party → Prop) (m : ℕ) (a : Store Λ × Ground Λ U) (a' : Vault Λ × Tables Λ U) : Prop :=
    a.1 = k.vault.store ∧ Loose h P e k B t s n (D m) a.2 a'.1 a'.2
  refine seq_exact (Rel := fun r r' => r.1 = r'.1 ∧ Inv (fun m j => j ∈ follows T N h ∧ j.val < m) 0 r.2 r'.2) ?_ ?_
  · refine call_on (c := .inr (.errors h s)) ?_
    have left : (laying h P o e k.fallen (.inr (.errors h s)) k.vault.store : Pieces Λ T N F _) =
        (fun u : Coins => (u.2.1, k.vault.store)) <$> readAt ⟨.inr (.errors s.1 h s), none⟩ := rfl
    rw [left, guarded, if_pos rfl, lawWith_map, law_readAt, read_set new, PMF.pure_map]
    exact Coupled.pure ⟨tape, rfl, c.congr (by simp)⟩
  rintro ⟨g', s₁⟩ ⟨_, t₁⟩ ⟨rfl, first⟩
  refine seq_exact (among_count (Inv := Inv fun m j => j ∈ follows T N h ∧ j.val < m) (fun j s t m l => ⟨l.1, l.2.congr fun i _ =>
    and_congr_right fun mi => ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u).resolve_right fun u => m (Fin.ext u ▸ mi), Nat.lt_succ_of_lt⟩⟩) ?_ first) ?_
  · rintro j ⟨w, x⟩ ⟨V, z⟩ m ⟨l, c⟩
    dsimp only at l c
    subst w
    by_cases fell : j ∈ k.fallen
    · have free : Free h k (.inl (turned (k.vault.store.2 h) (cellAt T N h k s j))) := by
        rw [cellAt, if_pos m]; exact free_flow _ _ (.inl ⟨_, _, rfl⟩) (.inr fell)
      rw [← c.vault.1]
      refine (noted_on (j := j) (c := .point h j true s) (f := id) (g := (·.2.1)) (if_neg fun u => u.2.2.1 fell) ?_ rfl rfl rfl c.below
        (by rw [cellAt, if_pos m, c.vault.1]; rfl) free (c.same _ free.1)).imp ?_
      · rw [guarded, if_neg (by simp), if_neg fun u => u.2.2 fell]
        exact congrArg (· <$> _) (funext fun _ => by rw [if_pos ⟨rfl, rfl⟩]; rfl)
      · rintro _ - ⟨_, _, _⟩ - ⟨l₁, l₂, rfl, q, v⟩
        exact ⟨l₁, l₂.trans c.vault.1, c.quiet q fell _ (fun i ne => and_congr_right fun _ =>
          ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u).resolve_right fun u => ne (Fin.ext u), Nat.lt_succ_of_lt⟩) fun _ => v⟩
    · refine call_on (c := .inr (.point h j true s)) ?_
      have new := c.unread fell fun u => lt_irrefl _ u.2
      obtain ⟨x', read, q⟩ := read_new (h := h) (e := e) (S := S) (.refl _) new.1 new.2
      rw [laying, if_pos ⟨rfl, rfl, fell, fun u => fell (out u)⟩, guarded, if_neg (by simp), if_pos ⟨rfl, rfl, fell⟩, lawWith_map]
      have cell : Wire.cell k.vault.store h j (h, j, .point s.1 s) = cellAt T N h k s j := by rw [cellAt, if_pos m]; rfl
      rw [law_readAt, cell]
      erw [read, PMF.pure_map]
      refine Coupled.pure ⟨if_pos m, rfl, ?_⟩
      dsimp only
      rw [if_pos ⟨rfl, rfl⟩]
      refine c.deal fell (by convert q using 1; simp only [valueAt, values, if_pos m, update_self]; rfl) fun i => ?_
      exact ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u.2).imp (⟨u.1, ·⟩) Fin.ext,
        fun u => u.elim (·.imp_right Nat.lt_succ_of_lt) fun u => by rw [u]; exact ⟨m, j.val.lt_succ_self⟩⟩
  rintro ⟨g'', s₂⟩ ⟨_, t₂⟩ ⟨rfl, l, c⟩
  refine seq_exact (among_count (Inv := Inv fun m j => j ∈ follows T N h ∨ Peer N h j ∧ j.val < m) (fun j s t m l => ⟨l.1, l.2.congr fun i _ => ?_⟩)
    ?_ ⟨l, c.congr fun j _ => by simp⟩) fun _ _ ⟨l₁, l₂, c⟩ => .pure ⟨by rw [l₁], ⟨_, _, _, rfl⟩, l₂,
      c.congr fun j _ => ⟨fun u => .inr ⟨u, j.2⟩, fun u => u.elim peer_of_follows (·.1)⟩⟩
  · by_cases mi : i ∈ follows T N h
    · simp only [mi, true_or]
    simp only [mi, false_or]
    exact and_congr_right fun pi => ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u).resolve_right fun u => m (Fin.ext u ▸ ⟨pi, mi⟩), Nat.lt_succ_of_lt⟩
  rintro j ⟨w, x⟩ ⟨V, z⟩ ⟨peer, m⟩ ⟨l, c⟩
  dsimp only at l c ⊢
  subst w
  generalize Keygen.Whole.through T N h (f g') g'' j = v
  by_cases fell : j ∈ k.fallen
  · have free : Free h k (.inl (turned (k.vault.store.2 h) (cellAt T N h k s j))) := by
      rw [cellAt, if_neg m]; exact free_flow _ _ (.inr ⟨_, _, rfl⟩) (.inr fell)
    rw [← c.vault.1]
    refine (noted_on (j := j) (c := .encrypt h j s v) (f := fun _ => v) (g := (v + ·.2.1)) (if_neg fun u => u.2.1 fell) ?_ rfl rfl rfl c.below
      (by rw [cellAt, if_neg m, c.vault.1]; rfl) free (c.same _ free.1)).imp ?_
    · rw [guarded, if_neg (not_not.2 rfl), if_pos fell, if_pos kept]
    · rintro _ - ⟨_, _, _⟩ - ⟨l₁, l₂, rfl, q, -⟩
      exact ⟨l₁, l₂.trans c.vault.1, c.quiet q fell _ (fun i ne => or_congr_right (and_congr_right fun _ =>
        ⟨fun u => (Nat.lt_succ_iff_lt_or_eq.1 u).resolve_right fun u => ne (Fin.ext u), Nat.lt_succ_of_lt⟩)) fun u => (m u).elim⟩
  · refine call_on (c := .inr (.encrypt h j s v)) ?_
    have new := c.unread fell fun u => u.elim m fun u => lt_irrefl _ u.2
    obtain ⟨x', read, q⟩ := read_new (h := h) (e := e) (S := S) (less v) new.1 new.2
    rw [laying, if_pos ⟨rfl, fell, fun u => fell (out u)⟩, guarded, if_neg (not_not.2 rfl), if_neg fell, lawWith_map]
    have cell : Wire.cell k.vault.store h j (h, j, .encrypt s.1 s) = cellAt T N h k s j := by rw [cellAt, if_neg m]; rfl
    rw [law_readAt, cell]
    erw [read, PMF.pure_map]
    have value : less v (values (T := T) (N := N) h e S j) = valueAt T N h e { V with given := update V.given j v } j := by
      simp only [valueAt, values, if_neg m, update_self]; rfl
    refine Coupled.pure ⟨?_, rfl, c.deal fell (value ▸ q) fun i => ?_⟩
    · show v + (less v _).2.1 = e.sealed j
      rw [value, valueAt, if_neg m]; dsimp only; rw [update_self, add_sub_cancel]
    · refine ⟨fun u => u.elim (.inl ∘ .inl) fun u => (Nat.lt_succ_iff_lt_or_eq.1 u.2).imp (.inr ⟨u.1, ·⟩) Fin.ext, fun u => ?_⟩
      exact u.elim (·.imp_right (·.imp_right Nat.lt_succ_of_lt)) fun u => by rw [u]; exact .inr ⟨peer, j.val.lt_succ_self⟩
end Dealer
end Graupel.Adaptive.Keygen.RoundsBack.Guard
