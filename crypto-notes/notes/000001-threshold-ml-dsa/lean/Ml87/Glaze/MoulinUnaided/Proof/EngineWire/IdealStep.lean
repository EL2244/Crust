import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.IdealWorld
-- A copy of `MoulinUnaided.Proof.EngineWire.IdealStep`, cut to what is used here, with no constant changed.
/-! # One step of a run in both forms of the network -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
variable {G : Setup} {F : Face G} {ρ : Rules G} {s s' : Crs G} {w' w : World G} {n : ℕ → Option ℕ}

/-- The world after a run's next message or its end. -/
def ending (w : World G) (c : ℕ) (a : Run G) : Option (Kept G) ⊕ Sent G × (Got G → PartyProg G (Option (Kept G))) → Seen G × World G
  | .inr (m, k) => (some (m.body, fun i => if i ∈ a.dg.1.new ∩ G.C then m.dealing (some i) else 0),
      { w with runs := w.runs.set c { a with wait := some (m.echo, k), first := if a.dg.2 = [] then m.body.ring else a.first }
               tags := (m.echo.filter (a.party ∈ ·.senders a.dg.1)).toList.map (⟨a.party, ·, a.dg, m.dealing, m.coin⟩) ++ w.tags })
  | .inl (some kept) => (some ({}, 0), { w with runs := w.runs.set c { a with wait := none, kept := kept }
                                                tags := [⟨a.party, .final, a.dg, 0, none⟩] ++ w.tags })
  | .inl none => (none, { w with runs := w.runs.set c { a with wait := none }, tags := [] ++ w.tags })
theorem settle_eq (w : World G) (c a p) : w.settle (real (F := F) ρ s) c a p = ending w c a <$> advance false p.run := by
  rw [World.settle, show (decide a.Leads && (real (F := F) ρ s).exact c) = false from Bool.and_false _, ← bind_pure_comp]
  refine congrArg _ (funext ?_)
  rintro ((_ | k) | ⟨m, k⟩)
  · rfl
  · exact congrArg pure (if_neg id)
  · rfl
def noted (w : World G) (lead : Prop) (r : Seen G × World G) (c : Coins G) : Option (Said G) × World G :=
  let τ := r.2.tags.head?.map fun τ => { τ with coin := if lead ∧ τ.echo ∈ [Echo.one, .two, .three] then some c else none }
  (r.1.map fun m => ⟨m.1, τ.map (·.echo), m.2⟩, { w with runs := r.2.runs, tags := τ.toList ++ w.tags })
theorem logged_eq (w : World G) (lead p) : ofCoins (logged (F := F) w lead p) =
    ofCoins (p ⟨w.runs, [], [], []⟩) >>= fun r => noted w lead r <$> ofCoins (Coin.unif (Coins G)) := by
  simp only [logged, ofCoins_seq]; rfl
/-- What the relay reads after the step of run `c`. -/
def After' (c : ℕ) (d : Digest G) (left : Option ℕ) (n : ℕ → Option ℕ) (r' : Option (Said G) × World G) (r : Seen G × World G) : Prop :=
  ∃ i e, (r.2.runs.map shown)[c]? = some (i, d, e) ∧ (d.2 = [] → e = none) ∧
    r'.1 = (r.1.map fun m => ⟨m.1, if left = some 0 then some .final else e.filter (i ∈ ·.senders d.1), m.2⟩) ∧
    Alike (update n c (if e = some .three then some 1 else left.map (· - 1))) r'.2 r.2
theorem link_settle (h : Alike n w' w) {c : ℕ} (hc : c < w.runs.length) {a' a : Run G} (e : trim { a' with wait := none } = trim { a with wait := none })
    {lead : Prop} (hl : a.dg.2 ≠ [] → (lead ↔ a.Leads)) {k left four} {p' p : Steps G (Kept G)}
    (t : Twins (a.party ∈ a.dg.1.old) (a.party ∈ a.dg.1.new) (Ends (a.party ∈ a.dg.1.new)) ⟨a.dg.2.length, k, left, four⟩ p' p)
    {d} (hd : a.dg = d := by rfl) : Link (After' c d left n) (ofCoins (logged w' lead fun x => x.settle (real (F := F) ρ s) c a' p'))
      (ofCoins (w.settle (real (F := F) ρ s') c a p)) := by
  subst hd
  obtain ⟨i', d', x', f', r', g', q', k'⟩ := a'
  obtain ⟨i, d, x, f, r, g, q, k₀⟩ := a
  simp only [trim, Run.mk.injEq, Option.map_none, true_and] at e
  obtain ⟨rfl, rfl, rfl, rfl, hg, hk⟩ := e
  simp only [logged_eq, settle_eq, ofCoins_fmap, bind_map_left]
  refine Link.same (Link.map (f := fun y => noted w' lead (ending ⟨w'.runs, [], [], []⟩ c ⟨i', d', x', f', r', g', q', k'⟩ y.1) y.2)
    ((Twin.link t).mono fun y' y m => ?_)) (.of_eq (by simp only [map_bind, Functor.map_map])) (.refl _)
  have at' (b : Run G) : ((w.runs.set c b).map shown)[c]? = some (shown b) := by simp [hc]
  obtain ⟨(_ | u') | ⟨m', f'⟩, z⟩ := y' <;> obtain (_ | u) | ⟨m₀, f⟩ := y <;> try exact m.elim
  · exact ⟨_, _, at' _, fun _ => rfl, rfl, h.set (τ' := []) (τ := []) (by simp [trim, hg, hk]) (fun _ _ _ _ x => by cases x) rfl nofun nofun⟩
  · refine ⟨_, _, at' _, fun _ => rfl, by simp [noted, ending, show left = some 0 from m.1], h.set (τ' := [_]) (τ := [_]) ?_ (fun _ _ _ _ x => by cases x) (by simp [norm]) (by simp) (by simp)⟩
    simp only [trim, hg, Option.map_some, show ({ u' with given := 0 } : Kept G) = { u with given := 0 } from m.2.1, Option.map_none]
  · obtain ⟨b', e', y', z'⟩ := m'
    obtain ⟨b, e, y, z₀⟩ := m₀
    obtain ⟨e1, e2, e3, ok, hz, next⟩ := m
    dsimp only at e1 e2 e3 ok hz next hl
    subst b e y
    have e0 : d'.2 = [] → e' = none := fun h0 => Option.eq_none_iff_forall_not_mem.2 fun x hx => (ok.2.1 x hx).2.2 (by simp [h0])
    refine ⟨_, _, at' _, e0, ?_, h.set ?_ ?_ ?_ ?_ ?_⟩
    · simp only [noted, ending, shown, Option.bind_some, Option.map_some, if_neg ok.2.2.1]
      cases e'.filter (i' ∈ ·.senders d'.1) <;> rfl
    · simp only [trim, hg, hk, Option.map_some]
    · rintro _ _ _ ⟨⟩ ⟨⟩
      exact ⟨_, _, next⟩
    · simp only [ending]
      cases he : e'.filter (i' ∈ ·.senders d'.1) with
      | none => rfl
      | some x =>
        obtain rfl : e' = some x := (Option.filter_eq_some_iff.1 he).1
        have hl := hl fun h0 => by cases e0 h0
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.append_nil, List.head?_cons, Option.map_some, norm]
        split_ifs with h1 h2
        · rw [hz ⟨(mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? h1.1))).1, by simpa [Opens] using h1.2⟩]
        · exact absurd ⟨hl.2 h1.1, h1.2⟩ h2
        · rfl
    · simp only [ending]
      cases e'.filter (i' ∈ ·.senders d'.1) <;> simp +contextual
    · intro x hx hf
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact absurd hf (ok.2.1 v (Option.filter_eq_some_iff.1 (Option.mem_toList.1 hv)).1).2.1
end MoulinUnaided.EngineWire
