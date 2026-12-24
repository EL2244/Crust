import ExactSeeds.SlotRuns.Statement.Addresses
import ExactSeeds.SlotRuns.Proof.AddressesFront
import ExactSeeds.SlotRuns.Proof.Held
import ExactSeeds.SlotRuns.Proof.Top
/-! Parties that hold some sharings only. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open Protocol (State MayStart)

namespace Addr
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {key : G.Sharings} {books : G.Ledger}

/-- What a first view needs reads the requests of batches, and no digest. -/
theorem needs_first {m m' : G.Mem ρ} (e : m.reqs = m'.reqs) (r l g g') (c w s) (h : (m.first r l g).Needs c w s) :
    (m'.first r l g').Needs c w s := by
  obtain ⟨a, la, n, ln, x, p, q⟩ := h
  simp only [Mem.first, e] at p q
  refine ⟨a, la, n, ln, x, ?_, ?_⟩
  · rcases c with _ | _ | _ <;> cases x <;> exact p
  · rcases c with _ | _ | _ <;> cases x <;> cases w <;> exact q
/-- A sharing that was given out stays so. -/
theorem given_grows (y) (c w s) (h : Given key books c w s) : Given key (books ++ y) c w s := by
  unfold Given at h ⊢
  cases e : Wire.batch c w with
  | none => rwa [e] at h
  | some b =>
    rw [e] at h
    obtain ⟨z, p, q⟩ := h
    exact ⟨z, by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 p).1]; exact p, q⟩

variable (ρ) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (key books) in
/-- The steps of a party lead to the view from a first view that needs given sharings only. -/
def Reached (u : G.Sight) : Prop := ∃ (m : G.Mem ρ) (r : RunReq Γ.N) (l : G.Plan) (g : G.Dg),
  r.attempts.length ≤ G.most ∧ r.attempts.Nodup ∧ r.gates ≠ [] ∧ (∀ c w n, (m.first r l g).Needs c w n → Given key books c w n) ∧
  Relation.ReflTransGen (fun u v : G.Sight => ∃ e ch y, u.Goes (image a.2 s) ∧ u.keep (image a.2 s) e = e ∧ ¬ u.Stops (image a.2 s) y.2 ∧
    v = u.next (image a.2 s) e ch y ∧
    Protocol.challenges Γ (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req (u.view ++ [u.said (image a.2 s) e]) = pure ch) (m.first r l g) u
variable {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {C : Finset G.H} {cap k : ℕ}
theorem Reached.grows (y) (u : G.Sight) (h : Reached ρ key books H a s u) : Reached ρ key (books ++ y) H a s u :=
  let ⟨m, r, l, g, most, once, gates, needs, path⟩ := h
  ⟨m, r, l, g, most, once, gates, fun c w n q => given_grows y c w n (needs c w n q), path⟩
theorem reached_closed : Closed H (a, image a.2 s) (Reached ρ key books H a s) :=
  fun _ e y ⟨m, r, l, g, most, once, gates, needs, path⟩ go keep clear => ⟨m, r, l, g, most, once, gates, needs,
    path.tail ⟨e, _, y, go, keep, clear, rfl, ExactSeeds.Proof.challenges_eq Γ _ (fun _ => rfl) _ _⟩⟩

variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {hash : Bytes → Prog Q R Out} {hid : G.Streams} {junk : G.H → G.Wires → G.Wires}
/-- On such views the parties that lack sharings test and send what the parties with all sharings do. -/
theorem agree (fits : G.Fits C k) :
    Agree (Reached ρ key books H a s) (lacking ρ C cap key hash a s hid junk books) (parties ρ C cap hash a s hid) where
  rules := rfl
  macs := rfl
  admits := rfl
  passes m i u := fun ⟨m₀, r, l, g, most, once, gates, needs, path⟩ => funext₂ fun y st => by
    have e := readsHeld H Γ G ρ C k a s m₀ r l g u (fun c x n => if Given key books c x n then _ else
      junk i (wires (Wire.value a.2 s st.values) m.named (some i)) c x n) (wires (Wire.value a.2 s st.values) m.named (some i))
      (hid.mix C m.streams) i fits most once gates path fun c x n q => if_pos (needs c x n q)
    simp only [lacking, parties, e.2]
  sends m i u := fun ⟨m₀, r, l, g, most, once, gates, needs, path⟩ => funext₂ fun y st => by
    have e := readsHeld H Γ G ρ C k a s m₀ r l g u (fun c x n => if Given key books c x n then _ else
      junk i (wires (Wire.value a.2 s st.values) m.named (some i)) c x n) (wires (Wire.value a.2 s st.values) m.named (some i))
      (hid.mix C m.streams) i fits most once gates path fun c x n q => if_pos (needs c x n q)
    simp only [lacking, parties, e.1]
/-- A request that fits and that the rules take has a first view of this kind. -/
theorem begins {m : G.Mem ρ} (e : m.reqs = books.map (·.1)) (st) (y : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ)
    (fit : ∀ i r l, y = .inr (.start i r l) → Fitting (ρ := ρ) key books r l) :
    Begins (lacking ρ C cap key hash a s hid junk books) (Reached ρ key books H a s) y m st := fun i r l q most => by
  by_cases may : i ∉ C ∧ MayStart Γ st i r
  · obtain ⟨-, -, -, -, -, -, once, gates, -⟩ := may
    exact .inr fun g => ⟨m, r, l, g, most, once, gates, fun c w n p => fit i r l q c w n (needs_first (by exact e) r l g _ c w n p), .refl⟩
  · exact .inl (if_neg may)

variable (ρ key H a s) in
/-- The list of batches holds the requests of the memory, and each open view is reached. -/
def Kept (x : G.Ledger × G.Mem ρ × State Γ.N (Held ρ)) : Prop := Open (Reached ρ key x.1 H a s) (image a.2 s) (x.1.map (·.1)) x.2.1
/-- What passes on fits, and the list of batches grows with the requests. -/
theorem passOn_some {z : G.Addressed ρ} {x : G.Ask ρ} (e : (passOn key books z).1 = some x) :
    (∃ y, (passOn key books z).2 = books ++ y) ∧
    grown (Q₀ := Q₀) (books.map (·.1)) (.inr x) = (passOn key books z).2.map (·.1) ∧
    ∀ i r l, x = .start i r l → (passOn key books z).2 = books ∧ Fitting (ρ := ρ) key books r l := by
  rcases z with ⟨r, y⟩ | z
  · cases e
    exact ⟨⟨_, rfl⟩, by simp [grown, passOn], fun _ _ _ q => nomatch q⟩
  cases z
  case plain z => cases z <;> cases e <;> exact ⟨⟨[], (List.append_nil _).symm⟩, rfl, fun _ _ _ q => nomatch q⟩
  case start i r l =>
    simp only [passOn] at e
    split at e
    · next fit => cases e; exact ⟨⟨[], (List.append_nil _).symm⟩, rfl, fun _ _ _ q => by cases q; exact ⟨rfl, fit⟩⟩
    · cases e
  all_goals cases e; exact ⟨⟨[], (List.append_nil _).symm⟩, rfl, fun _ _ _ q => nomatch q⟩
theorem passOn_none {z : G.Addressed ρ} (e : (passOn key books z).1 = none) : (passOn key books z).2 = books := by
  rcases z with ⟨r, y⟩ | z
  · cases e
  cases z
  case plain z => cases z <;> rfl
  all_goals rfl

variable {up : (y : Q₀) → Prog Q R (R₀ y)} {oracle : (z : G.Hash) → Prog Q R z.Ans}
/-- One ask that passes on: both sides give one program, which keeps the invariant. -/
theorem acts (fits : G.Fits C k) (hH : ∀ x, hash x = pure (H x)) {books books' : G.Ledger} {m : G.Mem ρ} {st}
    (h : Kept ρ key H a s (books, m, st)) (y : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ) (more : ∃ y, books' = books ++ y)
    (reqs : grown (books.map (·.1)) y = books'.map (·.1))
    (fit : ∀ i r l, y = .inr (.start i r l) → books' = books ∧ Fitting (ρ := ρ) key books r l) :
    front up oracle hash (a, image a.2 s) (lacking ρ C cap key hash a s hid junk books') y (m, st) =
      front up oracle hash (a, image a.2 s) (parties ρ C cap hash a s hid) y (m, st) ∧
    Leaves (fun r => Kept ρ key H a s (books', r.2))
      (front up oracle hash (a, image a.2 s) (lacking ρ C cap key hash a s hid junk books') y (m, st)) := by
  obtain ⟨z, rfl⟩ := more
  have h' := Open.mono h (Reached.grows z)
  have b : Begins (lacking ρ C cap key hash a s hid junk (books ++ z)) (Reached ρ key (books ++ z) H a s) y m st := fun i r l q => by
    rw [(fit i r l q).1]
    exact begins h.1 st y (fun i r l q => (fit i r l q).2) i r l q
  refine ⟨front_congr hH reached_closed (agree fits) y st b h', ?_⟩
  simp only [Kept, ← reqs]
  exact front_open hH reached_closed y st b h'
theorem leaves_over {α β : Type} {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves (fun x => P (f x)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)

/-- Both games run one program. -/
theorem onAddresses_eq (E : Rho → Mat) (fits : G.Fits C k) {α : Type} (B : G.Addresser ρ (.plain H E) α) :
    onAddresses ρ (.plain H E) C cap key junk a s B = G.onShares ρ (.plain H E) C cap a s (refusing ρ (.plain H E) key B) := by
  unfold onAddresses onShares refusing
  refine congrArg _ (funext fun hid => ?_)
  dsimp only
  rw [serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine congrArg (fun p => aside _ (_ <$> p)) (Hop.serve_congr (I := Kept ρ key H a s) ?_ ?_ B ⟨rfl, fun _ _ _ q => nomatch q⟩)
  · rintro (z | z) ⟨books, m, st⟩ h
    · dsimp only
      rw [serve_map, serve_call, Functor.map_map]
      exact congrArg _ (acts fits (fun _ => rfl) h (.inl z) ⟨[], (List.append_nil _).symm⟩ rfl fun _ _ _ q => nomatch q).1
    · dsimp only
      cases e : (passOn key books z).1 with
      | none => rfl
      | some x =>
        obtain ⟨more, reqs, fit⟩ := passOn_some (Q₀ := (World.plain H E).Q) e
        dsimp only [Option.elim]
        rw [serve_map, serve_call, Functor.map_map]
        exact congrArg _ (acts fits (fun _ => rfl) h (.inr x) more reqs fun i r l q => fit i r l (Sum.inr.inj q)).1
  · rintro (z | z) ⟨books, m, st⟩ h
    · exact leaves_over (acts fits (fun _ => rfl) h (.inl z) ⟨[], (List.append_nil _).symm⟩ rfl fun _ _ _ q => nomatch q).2
    · dsimp only
      cases e : (passOn key books z).1 with
      | none => exact (passOn_none e).symm ▸ h
      | some x =>
        obtain ⟨more, reqs, fit⟩ := passOn_some (Q₀ := (World.plain H E).Q) e
        exact leaves_over (acts fits (fun _ => rfl) h (.inr x) more reqs fun i r l q => fit i r l (Sum.inr.inj q)).2

/-- The program that plays the refusals makes no more calls of a class than the program itself. -/
theorem refusing_calls {W : World} {α : Type} {B : G.Addresser ρ W α} {o : (W.Q ⊕ G.Hash) ⊕ G.Addressed ρ → Bool}
    {o' : (W.Q ⊕ G.Hash) ⊕ G.Ask ρ → Bool} {n : ℕ} (h : B.Calls o n) (up : ∀ z, o' (.inl z) = o (.inl z))
    (name : ∀ r, o' (.inr (.plain (.name r))) = false) (other : ∀ x, o' (.inr x) = o (.inr (.other x))) :
    (refusing ρ W key B).Calls o' n := by
  refine ((Prog.Calls.serve (k := 1) ?_ h _).mono (Nat.one_mul n).le).map
  rintro (z | z) books
  · exact ((Prog.Calls.call _).mono (by rw [up, Nat.one_mul])).map
  · dsimp only
    cases e : (passOn key books z).1 with
    | none => trivial
    | some x =>
      refine ((Prog.Calls.call _).mono ?_).map
      rcases z with ⟨r, y⟩ | z
      · cases e; simp [name]
      · obtain rfl : x = z := by
          cases z
          case plain z => cases z <;> cases e <;> rfl
          case start => simp only [passOn] at e; split at e <;> cases e; rfl
          all_goals cases e; rfl
        rw [other, Nat.one_mul]
end Addr

theorem addresses : Addresses := fun H E Γ G ρ C cap k key junk a s α B fits =>
  ⟨congrArg _ (Addr.onAddresses_eq E fits B), fun n h => by
    refine ⟨Addr.refusing_calls h.1 ?_ ?_ ?_, Addr.refusing_calls h.2.1 ?_ ?_ ?_, Addr.refusing_calls h.2.2.1 ?_ ?_ ?_,
      Addr.refusing_calls h.2.2.2.1 ?_ ?_ ?_, Addr.refusing_calls h.2.2.2.2 ?_ ?_ ?_⟩
    all_goals
      intro x
      first | rfl | (rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _⟩ <;> rfl)⟩
theorem winsAddressed : WinsAddressed := fun H E Γ G ρ C cap k key junk strong B fits => by
  simp only [gameAt, game, Addr.onAddresses_eq E fits]
theorem realizesAddressed : RealizesAddressed := fun H E Γ G ρ C cap k key junk a s α B n fits hn => by
  have h := addresses H E Γ G ρ C cap k key junk a s α B fits
  intro W
  rw [h.1]
  exact realizes H E Γ G ρ C cap k a s α _ n fits (h.2 n hn)
end ExactSeeds.SlotRuns.Proof
