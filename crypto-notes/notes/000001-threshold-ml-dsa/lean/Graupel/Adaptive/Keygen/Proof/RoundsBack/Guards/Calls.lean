import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Frame
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Plain
/-! # Part (b) on real messages, the points and the commitment of h: pads, tags and views under both stores -/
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
open Wire.Guard (Padding Tagging leaves_keep inside_share inside_stream)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes} {S : Stand}
  {C : Finset Party} {A : Secret Λ → Prop} {V : Vault Λ} {x : Ground Λ U} {z : Tables Λ U} {α : Type}

variable (P) in
/-- The results are equal, the stores stay, and the tables gain equal values at cells of A. -/
def Still (A : Secret Λ → Prop) (V : Vault Λ) (x : Ground Λ U) (z : Tables Λ U) (r : α × Store Λ × Ground Λ U) (r' : α × Vault Λ × Tables Λ U) : Prop :=
  r.1 = r'.1 ∧ r.2.1 = V.store ∧ r'.2.1 = V ∧ Quiet P A x r.2.2 z r'.2.2
theorem Still.split {r : α × Store Λ × Ground Λ U} {r'} (q : Still P A V x z r r') :
    ∃ u x' z', r = (u, V.store, x') ∧ r' = (u, V, z') ∧ Quiet P A x x' z z' :=
  ⟨r.1, r.2.2, r'.2.2, by rw [← q.2.1], by rw [q.1, ← q.2.2.1], q.2.2.2⟩
theorem seq_exact {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {H : Hosting R σ} {H' : Hosting R' τ}
    {Rel : α × σ → β × τ → Prop} {W : γ × σ → δ × τ → Prop} {p : Prog Q R α} {q : Prog Q' R' β} {f : α → Prog Q R γ} {g : β → Prog Q' R' δ} {s t}
    (c : Exact Rel (lawWith H p s) (lawWith H' q t)) (k : ∀ x y, Rel x y → Exact W (lawWith H (f x.1) x.2) (lawWith H' (g y.1) y.2)) :
    Exact W (lawWith H (p >>= f) s) (lawWith H' (q >>= g) t) := by simpa only [add_zero] using seq_on c k
theorem call_on {c} {w} {Rel : Told Λ c × Store Λ × Ground Λ U → Told Λ c × Vault Λ × Tables Λ U → Prop} {ε}
    (m : Coupled (fun r r' => Rel (r.1.1, r.1.2, r.2) (r'.1.1, r'.1.2, r'.2)) 1 ε (lawWith (pieces h U e S) (laying h P o e C c w) x)
      (lawWith (sheets U) (guarded N h (relay T N F P) C e S c V) z)) :
    Coupled Rel 1 ε (lawWith (storeL h U P o e S C) (call c) (w, x)) (lawWith (storeR h U P e S C) (call c) (V, z)) := by
  rw [lawWith_call, lawWith_call]; exact m.map
/-- A call that both stores pass to the real store, and that keeps the keys. -/
theorem plain_on (keep : Retains U) {c : Keygen.Links.Prim Λ} (l : (laying h P o e C (.inr c) V.store : Pieces Λ T N F _) = real P C c V.store)
    (r : guarded N h (relay T N F P) C e S (.inr c) V = V.real N (relay T N F P) C (.inr c))
    (i : Wire.Guard.Inside (V.store.2 (caller c)) A (Ring.answer N ∅ c V.store.1)) (stay : Leaves (·.2 = V.store.1) (Ring.answer N ∅ c V.store.1))
    (out : outs C V.store.2 c = V.store.2) (q : z.2 = x.1) (s : ∀ c, A c → x.2.2.1 c = z.1 (.inr c)) :
    Exact (Still P A V x z) (lawWith (storeL h U P o e S C) (prim c) (V.store, x)) (lawWith (storeR h U P e S C) (prim c) (V, z)) := by
  refine call_on (c := .inr c) ?_
  rw [l, r]
  refine (real_same keep i q s).imp fun r _ r' _ ⟨a, a', g, p⟩ => ?_
  have w : r.1.2 = V.store := Prod.ext (p _ stay).1 ((p _ stay).2.trans out)
  exact ⟨a, w, by rw [a', w], g⟩
/-- A loop over the parties. -/
theorem among_on {β : Type} [Zero β] {p : Party → Prop} {f : Party → Steps Λ β} (q : z.2 = x.1) (s : ∀ c, A c → x.2.2.1 c = z.1 (.inr c))
    (step : ∀ j x z, p j → z.2 = x.1 → (∀ c, A c → x.2.2.1 c = z.1 (.inr c)) → Exact (Still P A V x z)
      (lawWith (storeL h U P o e S C) (f j) (V.store, x)) (lawWith (storeR h U P e S C) (f j) (V, z))) :
    Exact (Still P A V x z) (lawWith (storeL h U P o e S C) (among p f) (V.store, x)) (lawWith (storeR h U P e S C) (among p f) (V, z)) := by
  have := each_on (H := storeL h U P o e S C) (H' := storeR h U P e S C) (ε := 0) (f := fun j => if p j then f j else pure 0)
    (f' := fun j => if p j then f j else pure 0) (Post := fun _ _ _ => True)
    (Le := fun u v => u = v ∨ v.1.1 = u.1.1 ∧ v.2.1 = u.2.1 ∧ Quiet P A u.1.2 v.1.2 u.2.2 v.2.2)
    (Pre := fun _ u => u.1.1 = V.store ∧ u.2.1 = V ∧ u.2.2.2 = u.1.2.1 ∧ ∀ c, A c → u.1.2.2.2.1 c = u.2.2.1 (.inr c))
    (fun _ => .inl rfl) ?_ (fun _ _ _ _ _ _ => trivial) ?_ (s := ((V.store, x), V, z)) fun _ => ⟨rfl, rfl, q, s⟩
  · rw [mul_zero] at this
    refine this.mono (fun r r' ⟨c, l, _⟩ => ?_) le_rfl le_rfl
    rcases l with l | ⟨l₁, l₂, g⟩
    · obtain ⟨l₁, l₂⟩ := Prod.ext_iff.1 l
      dsimp only at l₁ l₂
      exact ⟨c, by rw [← l₁], by rw [← l₂], by rw [← l₁, ← l₂]; exact .refl q⟩
    · exact ⟨c, l₁, l₂, g⟩
  · rintro u v w (rfl | ⟨a₁, a₂, g⟩) (rfl | ⟨b₁, b₂, g'⟩)
    exacts [.inl rfl, .inr ⟨b₁, b₂, g'⟩, .inr ⟨a₁, a₂, g⟩, .inr ⟨b₁.trans a₁, b₂.trans a₂, g.trans g'⟩]
  · rintro j ⟨⟨w, x⟩, V', z⟩ ⟨l₁, l₂, q, s⟩
    dsimp only at l₁ l₂ q s
    subst l₁ l₂
    split_ifs with m
    · exact (step j x z m q s).imp fun r _ r' _ ⟨c, l₁, l₂, g⟩ => ⟨c, .inr ⟨l₁, l₂, g⟩, trivial, fun _ _ _ =>
        ⟨l₁, l₂, g.gains.below.1, fun c m => g.gains.same (s c m)⟩⟩
    · exact Coupled.pure ⟨rfl, .inl rfl, trivial, fun _ _ => id⟩
/-- A pad, where h adds no offset. -/
theorem pad_on (keep : Retains U) (kept : S.keep) {i ι} (n : ¬ (i = h ∧ ι = 23)) (s u) (q : z.2 = x.1)
    (a : ∀ c, Padding c → x.2.2.1 c = z.1 (.inr c)) :
    Exact (Still P Padding V x z) (lawWith (storeL h U P o e S C) (prim (.pad i ι s u)) (V.store, x))
      (lawWith (storeR h U P e S C) (prim (.pad i ι s u)) (V, z)) :=
  plain_on keep (show real P C (.pad i ι s (ite _ _ _)) _ = _ by rw [if_neg n]) (by rw [guarded, if_neg fun c => c.2 kept])
    (.map (inside_share _ _ _ _ fun _ _ _ => trivial)) (leaves_keep _) rfl q a
theorem tags_on (keep : Retains U) (s : Seat Λ) (u) (q : z.2 = x.1) (a : ∀ c, Tagging V s.me u s.hist c → x.2.2.1 c = z.1 (.inr c)) :
    Exact (Still P (Tagging V s.me u s.hist) V x z) (lawWith (storeL h U P o e S C) (s.tagsTo N u) (V.store, x))
      (lawWith (storeR h U P e S C) (s.tagsTo N u) (V, z)) :=
  among_on q a fun j _ _ m q a => plain_on keep (c := .tag s.me j u s.hist) rfl rfl (.map (inside_stream _ _ _ _ ⟨j, m.2, rfl⟩)) (leaves_keep _) rfl q a
theorem law_lower (p : Below T N F α) (z : Tables Λ U) :
    lawWith (sheets U) (lower N p) z = (lawWith (Back.Gather.low U) p z.2).map fun r => (r.1, z.1, r.2) := by
  induction p generalizing z with
  | ret u => exact (PMF.pure_map (fun r : α × Low U => (r.1, z.1, r.2)) (u, z.2)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun u => ih u z)).trans (PMF.map_bind ..).symm
  | ask c k ih =>
    refine (congrArg (PMF.bind · _) (sheets_deep c z)).trans ((PMF.bind_map ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm))
    exact congrArg _ (funext fun r => ih r.1 (z.1, r.2))
/-- Code on views reads the same oracles in both games. -/
theorem take_on (keep : Retains U) {p : Keygen.Whole.Code α} (mild : Back.Gather.Gentle p) (q : z.2 = x.1) :
    Exact (fun r r' => Still P A V x z r r' ∧ Keygen.Whole.Reads (part (fixed P r.2.2.1)) p r.1)
      (lawWith (storeL h U P o e S C) (p.via fun c => (.ask (.inl c) .ret : Steps Λ _)) (V.store, x))
      (lawWith (storeR h U P e S C) (p.via fun c => (.ask (.inl c) .ret : Steps Λ _)) (V, z)) := by
  induction p generalizing x z with
  | ret u => exact .pure ⟨⟨rfl, rfl, rfl, .refl q⟩, rfl⟩
  | draw l k ih => exact mild.elim
  | ask c k ih =>
    have one : Exact (fun r r' => Still P A V x z r r' ∧ part (fixed P r.2.2.1) c = some r.1) (storeL h U P o e S C (.inl c) (V.store, x))
        (storeR h U P e S C (.inl c) (V, z)) := by
      have l : laying h P o e C (.inl c) V.store = (·, V.store) <$> (lower N (Back.Gather.lift (P := P) c) : Lower Λ T N F _).via down := by
        rcases c with c | c
        · rfl
        · simp only [laying, keeping, Vault.real, Wire.running, serve_call, via_map, Functor.map_map]; rfl
      have r : guarded N h (relay T N F P) C e S (.inl c) V = (·, V) <$> (lower N (Back.Gather.lift (P := P) c) : Lower Λ T N F _) := by
        rcases c with c | c
        · rfl
        · simp only [guarded, Vault.real, Wire.running, serve_call, Functor.map_map]; rfl
      refine Coupled.map ?_
      rw [l, r]
      refine map_on ((within_same (A := fun _ => False) keep (by
        rcases c with c | c; exacts [within_relay (P := P) (.inl (.inl c)), within_relay (.inr c)]) q
        fun _ => False.elim).imp fun u m u' m' g => ⟨⟨g.1, rfl, rfl, g.2.mono fun _ => False.elim⟩, ?_⟩)
      rw [law_lower] at m'
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
      rw [part_fixed, ← g.2.gains.below.1, g.1]
      exact (Back.Gather.lift_mem mild.1 hw).1
    refine one.bind fun r _ r' _ ⟨⟨a, l₁, l₂, g⟩, m⟩ => ?_
    obtain ⟨u, w, x'⟩ := r; obtain ⟨u', V', z'⟩ := r'
    dsimp only at a l₁ l₂ g m ⊢
    subst a l₁ l₂
    exact (ih u (mild.2 u) g.gains.below.1).imp fun r _ r' _ ⟨⟨a, l₁, l₂, g'⟩, m'⟩ =>
      ⟨⟨a, l₁, l₂, g.trans g'⟩, u, One.Grows.part g'.gains.below.2.1 _ _ m, m'⟩

/-! ## These cells are not apart -/
variable {k : Wire.Desk Λ} {B : Option (Finset Party)} {i : Party} {a : Order Λ} {n : ℕ}
theorem padding_free {c : Secret Λ} (m : Padding c) : ¬ Apart h k c := by
  rcases c with ⟨n, i, j, _ | _ | _ | _ | _⟩ | c <;> first | exact m.elim | exact fun ⟨_, _, c⟩ => c
theorem tag_free {n i j u s} : ¬ Apart h k (.inl (n, i, j, .tag u s)) := fun ⟨_, _, c⟩ => c
theorem tagging_free {i u s c} (m : Tagging V i u s c) : ¬ Apart h k c := by
  obtain ⟨j, -, rfl⟩ := m
  unfold turned; split_ifs <;> exact tag_free
theorem tested_free {c} (m : Wire.Guard.Tested k i c) : ¬ Apart h k c := by
  rcases c with ⟨n, j, j', _ | _ | _ | _ | _⟩ | c <;> first | exact m.elim | exact tag_free

/-! ## Ends of orders -/
theorem sound_echoed {s} (m : k.Sound N h i a s V) : Echoed N { bare k with vault := ⟨V.store, 0, 0, 0⟩ } i a s := ⟨m.1, fun r => (m.2 r).1⟩
/-- A step with no message. -/
theorem ends_none {s} (c : Core h P e { k with seats := update k.seats i s, vault := V } B n x z) :
    Ends h U P d b o e y S k B i a n ((none, none, s), V.store, x) ((none, none, s), V, z) := by
  rw [Ends, endL, endR, if_neg (fun c => nomatch c.1), if_neg fun c => nomatch c.1]
  exact .pure ⟨rfl, ⟨rfl, c⟩, rfl⟩
theorem Ends.more {n' r r'} (c : Ends h U P d b o e y S k B i a n r r') (m : n ≤ n') : Ends h U P d b o e y S k B i a n' r r' :=
  c.imp fun _ _ _ _ u => ⟨u.1, ⟨u.2.1.1, u.2.1.2.more m⟩, u.2.2⟩
/-- A message with no store, after which the layer does no more. The relation must hold for each draw in the seat. -/
theorem ends_sent {m s} (sound : k.Sound N h i a s V) (plain : i ≠ h ∨ (k.seats i).round ≠ 30 ∧ s.round ≠ 24 ∧ s.round ≠ 23)
    (c : ∀ g, Core h P e (sent k i { s with draw := g } V) B n x z) :
    Ends h U P d b o e y S k B i a n ((some m, none, s), V.store, x) ((some m, none, s), V, z) := by
  obtain ⟨g, q⟩ := exacted_keeps (T := T) (y i).1 s m
  have : endR h P d b o e y k i a (some m, none, s) V = (pure (some (exacted T (y i).1 s m).2, sent k i { s with draw := g } V) : Lower Λ T N F _) := by
    rw [endR, if_neg fun c => c.2 sound]
    dsimp only
    rw [q]
    by_cases l : i ≠ h
    · exact if_pos l
    obtain ⟨l₁, l₂, l₃⟩ := plain.resolve_left l
    simp only [if_neg l, if_neg l₁, if_neg l₃, pure_bind, l₂, decide_false, Bool.or_false]
    rfl
  rw [Ends, this, endL, if_neg fun c => c.2 (sound_echoed sound)]
  dsimp only
  rw [q]
  exact .pure ⟨rfl, ⟨rfl, c g⟩, rfl⟩
theorem Next.draw {s s' : Seat Λ} {p v} (m : Next s s' p v) (g) : Next s { s' with draw := g } p v :=
  ⟨m.me, m.round, m.hist, m.view, m.held, m.dealt, m.vows, m.vow, m.opening⟩
/-- The relation after a message in a round in which h neither deals, commits nor opens, and nobody stores. -/
theorem Midway.sent {X s p v G} (c : Midway h P e k B i X n x V z) (heard : Heard N k i p V G) (next : Next (k.seats i) s p v)
    (takes : Takes (part (fixed P x.1)) (k.seats i).view (k.seats i).round (p.reply 0 0 0 0 0) v)
    (r : (k.seats i).round ≠ 31 ∧ (i ≠ h ∨ (k.seats i).round ≠ 23 ∧ (k.seats i).round ≠ 29 ∧ (k.seats i).round ≠ 30))
    (new : ∀ n j j' u s', X (.inl ((n, min j j', max j j'), j', j, .tag u s')) →
      j = i ∧ s' = (k.seats i).hist ∨ n = Wire.Guard.names k j' j ∧ Made (sent k i s V) j' s' u) :
    Core h P e (sent k i s V) B n x z := by
  have m : Moved (fixed P x.1) k (Wire.Guard.sent k i s V) i s p v := ⟨Wire.Guard.turned_sent c.store (by rw [next.hist]), next, rfl, takes⟩
  have rd := next.round; have q := m.range
  refine ⟨c.below, c.fell, c.hashes, c.size, m.order c.order c.prints c.mem heard ?_ c.order.base (if_neg r.1).symm, m.tags c.order c.tags new,
    m.prints c.order c.prints (r.2.imp_right (·.2)) (by rw [c.vault]; rfl) rfl rfl, c.cells.turned m.turned rfl (by rw [c.vault]; rfl) fun _ u => ?_⟩
  · rw [m.said_old (r.2.imp Ne.symm fun u => by omega)]; exact c.order.dealt
  · rw [next.dealt, if_neg (r.2.resolve_left (· u)).1]
end Graupel.Adaptive.Keygen.RoundsBack.Guard
