import Glaze.Game.Proof.Keys.NamesOps
import Glaze.Game.Proof.Keys.NamesToss
import MoulinUnaided.Proof.EngineWire.MidKeep
/-! # Names: the invariant of the channel code -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Tight Valid Responds Before)
open Glaze.Game (OnKeys.Ends OnKeys.Shaped)
variable {G : Setup} {F : Face G} {Φ : Suite G} (s : Crs G) (ρ : Rules G)

abbrev Nonces (G : Setup) := Moulin.Engine.Party G → ℕ ⊕ ℕ
variable (Φ) in
/-- Toss 3 of a session. -/
def third (t : Moulin.Engine.Task G) (ns : Nonces G) : Φ.plan.S := ((t, ns), .three)
def opens (r : Common G) (j : Moulin.Engine.Party G) : Piece := ((r.aux j).headD 0 : ℕ)
def bodies (l : List (Common G)) : List (Body G) := l.map (·.body)
/-- The late holder has opened with `o` on the view `d`, and the toss has the value `v`. -/
def Settled (z : Tosses.State Φ.plan) (n : Φ.plan.S) (i : Moulin.Engine.Party G) (d : Digest G) (v : Value G) (o : Piece) : Prop :=
  (∃ c, z.vowed (n, i) = some (c, some o)) ∧ z.done n = some (d, v)
/-- Where a run of a first honest party stands. -/
inductive Stand (z : Tosses.State Φ.plan) (non : Option (Nonces G)) (lst : List ℕ) (a : Moulin.Engine.Run G) : Prop
  | early (e k) : a.wait = some (e, k) → a.kept = none → e ≠ some .three → e ≠ some .final →
      (∀ g : Got G, Before s a.dg.1 (g.body :: bodies a.dg.2) (k g).run) → (∀ ns ∈ non, ∃ c, z.vowed (third Φ a.dg.1 ns, a.party) = some (c, none) ∧
        Φ.entry (a.dg.2.getLast?.elim lst (·.aux a.party)) .three = c) → Stand z non lst a
  | shown (k ns v o) : a.wait = some (some .three, k) → a.kept = none → non = some ns → a.dg.2 ≠ [] →
      (∀ g : Got G, Responds s a.dg.1 (bodies a.dg.2) (challenge g.coin.2.2) (k g).run) → Settled z (third Φ a.dg.1 ns) a.party a.dg v o →
      lst = [o.val] → Stand z non lst a
  | heard (k ns v r l) : a.wait = some (none, k) → a.kept = none → non = some ns → a.dg.2 = r :: l → l ≠ [] →
      (∀ g : Got G, OnKeys.Ends (Tight s a.dg.1 (bodies l) (challenge v.1.1.2.2) (fun j e => g.body.ring (.z (.rk j e))) (g.body.ring (.z .ck))) (k g).run) →
      Settled z (third Φ a.dg.1 ns) a.party (a.dg.1, l) v (opens r a.party) →
      (∀ j ∈ a.dg.1.old, ∃ pad, j ≠ a.party → z.com (third Φ a.dg.1 ns, j, opens r j) = some ((Φ.plan.list (third Φ a.dg.1 ns) (a.dg.1, l) j).1, pad)) →
      Stand z non lst a
  | over : a.wait = none → (a.kept.isSome → Ok s z (last a.dg) ∧ nameOf (last a.dg).1 = nameOf a.dg ∧ a.dg.2 ≠ []) → Stand z non lst a
structure RunOk (N : ℕ → Option (Nonces G)) (L : ℕ → List ℕ) (z : Tosses.State Φ.plan) (b : Notice G) (c : ℕ) (a : Moulin.Engine.Run G) : Prop where
  ok : a.dg.1.Ok
  batch : a.dg.1.to = none
  named : a.dg.2 ≠ [] → ∃ ns, N c = some ns ∧ nameOf a.dg = (a.dg.1, ns)
  nonce : ∀ ns, N c = some ns → ns a.party = .inl c ∧ b.2 c = ns
  view : ∃ d, b.1[c]? = some (a.party, d) ∧ (a.Leads → a.wait.isSome ∨ a.kept.isSome → d = a.dg)
  stand : a.Leads → Stand s z (N c) (L c) a
structure Inv (N : ℕ → Option (Nonces G)) (L : ℕ → List ℕ) (l : List (Moulin.Engine.Run G)) (z : Tosses.State Φ.plan) (b : Notice G) : Prop where
  runs : ∀ c a, l[c]? = some a → RunOk s N L z b c a
  len : b.1.length = l.length
  cap : l.length ≤ ρ.nb
  fresh : ∀ c, l.length ≤ c → N c = none
  pending : Pending z
  vowed : ∀ t ns e i, z.vowed (((t, ns), e), i) ≠ none → ∃ c a, l[c]? = some a ∧ a.party = i ∧ a.dg.1 = t ∧ N c = some ns
/-- What a move keeps. -/
def After' (x : Move F Φ) (u : Base Φ) (b : Notice G) (r : x.Reply × Desk G) (u' : Base Φ) : Prop :=
  Inv s ρ r.2.nonces r.2.listed u'.1.runs u'.2 (note x r.1 b) ∧ (∀ y, Ok s u.2 y → Ok s u'.2 y) ∧ (∀ c y, Done u.1 c y → Done u'.1 c y) ∧
    match x, r.1 with
    | .pass c .., some _ => c ∉ u.1.passed ∧ ∀ y ∈ b.1[c]?, Done u'.1 c (last y.2)
    | _, _ => True
def Moves (x : Move F Φ) : Prop := ∀ (D : Desk G) (u : Base Φ) b, Inv s ρ D.nonces D.listed u.1.runs u.2 b →
  Wp (lowly s ρ) (wire limits s.W x D) u (After' s ρ x u b)

variable {s ρ} {N : ℕ → Option (Nonces G)} {L : ℕ → List ℕ} {l : List (Moulin.Engine.Run G)} {z z' : Tosses.State Φ.plan} {b : Notice G} {a : Moulin.Engine.Run G} {c : ℕ}
theorem late_third (hG : G.Ok) (ok : a.dg.1.Ok) (lead : a.Leads) (ns) : Φ.plan.late (third Φ a.dg.1 ns) = {a.party} := by
  ext i
  rw [third, mem_late hG ok, if_neg nofun, mem_singleton, show (honest a.dg.1.old).head? = some a.party from lead]
  exact ⟨fun h => (Option.some.inj h.2).symm, fun h => by subst h; exact ⟨(mem_sdiff.1 (head_mem lead)).1, rfl⟩⟩
theorem who_third (hG : G.Ok) {t : Moulin.Engine.Task G} (ok : t.Ok) (ns) : Φ.plan.who (third Φ t ns) = t.old := holders_eq hG (s := (t, ns)) ok _
theorem Stand.calm {ex cm non lst} (hG : G.Ok) (ok : a.dg.1.Ok) (lead : a.Leads) (h : Calm ex cm z z')
    (hx : ∀ ns ∈ non, ¬ ex (third Φ a.dg.1 ns, a.party)) (st : Stand s z non lst a) : Stand s z' non lst a := by
  have keep (ns) (hn : ns ∈ non) {v} (e : z.vowed (third Φ a.dg.1 ns, a.party) = some v) :=
    h.stable _ _ (late_third hG ok lead ns) (by rw [e]; nofun) fun c => absurd c (hx ns hn)
  rcases st with ⟨e, k, h1, h2, h3, h4, h5, h6⟩ | ⟨k, ns, v, o, h1, h2, h3, h4, h5, ⟨⟨c, h6⟩, h7⟩, h8⟩ |
    ⟨k, ns, v, r, l, h1, h2, h3, h4, h5, h6, ⟨⟨c, h7⟩, h8⟩, h9⟩ | ⟨h1, h2⟩
  · exact .early e k h1 h2 h3 h4 h5 fun ns hn => let ⟨c, w, w'⟩ := h6 ns hn; ⟨c, (keep ns hn w).1.trans w, w'⟩
  · exact .shown k ns v o h1 h2 h3 h4 h5 ⟨⟨c, (keep ns h3 h6).1.trans h6⟩, (keep ns h3 h6).2.1.trans h7⟩ h8
  · exact .heard k ns v r l h1 h2 h3 h4 h5 h6 ⟨⟨c, (keep ns h3 h7).1.trans h7⟩, (keep ns h3 h7).2.1.trans h8⟩ fun j hj =>
      let ⟨pad, w⟩ := h9 j hj; ⟨pad, fun ne => (keep ns h3 h7).2.2 _ _ _ (w ne)⟩
  · exact .over h1 fun k => ⟨h.valid (h2 k).1, (h2 k).2⟩
/-- Calls that open no commitment of a first honest party at its toss 3, and make none. -/
theorem Inv.calm {ex} (hG : G.Ok) (I : Inv s ρ N L l z b) (h : Calm ex (fun _ => False) z z')
    (hx : ∀ c a ns, l[c]? = some a → a.Leads → N c = some ns → ¬ ex (third Φ a.dg.1 ns, a.party)) : Inv s ρ N L l z' b :=
  ⟨fun c a e => let R := I.runs c a e; ⟨R.ok, R.batch, R.named, R.nonce, R.view, fun q => (R.stand q).calm hG R.ok q h fun ns n => hx c a ns e q n⟩,
    I.len, I.cap, I.fresh, h.pending, fun t ns e i v => I.vowed t ns e i ((h.new _ v).resolve_right id)⟩
theorem Inv.settled (I : Inv s ρ N L l z b) (e : l[c]? = some a) (lead : a.Leads) (k : a.kept.isSome) :
    a.wait = none ∧ Ok s z (last a.dg) ∧ nameOf (last a.dg).1 = nameOf a.dg ∧ a.dg.2 ≠ [] := by
  rcases (I.runs c a e).stand lead with ⟨_, _, -, h, -⟩ | ⟨_, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, -, h, -⟩ | ⟨h1, h2⟩
  iterate 3 simp [h] at k
  exact ⟨h1, h2 k⟩
theorem wp_op {x : Op F} {u : Base Φ} {P : x.Ans × Parties G → Prop} (h : All P (parties ρ s x u.1)) :
    Wp (lowly s ρ) (op (Γ := Φ) x) u fun r u' => u'.2 = u.2 ∧ P (r, u'.1) := fun _ _ c => ⟨c.1, c.2 P h⟩
theorem wp_look {u : Base Φ} : Wp (lowly s ρ) (op (F := F) (Γ := Φ) .look) u fun r u' =>
    r = u.1.runs.map (fun a => (a.party, a.dg, a.wait.bind (·.1))) ∧ u' = u :=
  (wp_op all_look).mono fun _ u' h => by
    obtain ⟨P, z⟩ := u; obtain ⟨P', z'⟩ := u'; obtain ⟨rfl, e⟩ := h; cases e; exact ⟨rfl, rfl⟩
theorem wp_toss {x : Tosses.Call Φ.plan} {u : Base Φ} : Wp (lowly s ρ) (prim (F := F) (.toss x)) u fun r u' =>
    u'.1 = u.1 ∧ (r, u'.2) ∈ (Tosses.host false x u.2).support := fun _ _ c => c
theorem wp_still {ι β : Type} {f : ι → Code F Φ β} (h : ∀ x u, Wp (lowly s ρ) (f x) u fun _ u' => u' = u) (l : List ι) (u : Base Φ) :
    Wp (lowly s ρ) (l.mapM f) u fun _ u' => u' = u := Wp.mapM (· = u) (fun x _ e => e ▸ h x _) l u rfl
theorem wp_tested (i e d x tags) (u : Base Φ) : Wp (lowly s ρ) (tested (F := F) i e d x tags) u fun _ u' => u' = u :=
  .map (wp_still (fun _ _ _ _ c => c) _ u)
theorem wires_of_moves (hG : G.Ok) (h : ∀ x : Move F Φ, (∀ j t, x = .start j t → t.to = none) → Moves s ρ x) :
    Wired s ρ F fun D (u : Base Φ) b => Inv s ρ D.nonces D.listed u.1.runs u.2 b where
  init n := ⟨nofun, rfl, Nat.zero_le _, fun _ _ => rfl, nofun, fun _ _ _ _ c => absurd rfl c⟩
  few D u b I := by
    let f (c : ℕ) : Option Φ.plan.S := u.1.runs[c]?.bind fun a => (D.nonces c).map (third Φ a.dg.1)
    have sub : some '' {x | ∃ y, step Φ y = x ∧ Ok s u.2 y} ⊆ f '' (range u.1.runs.length : Finset ℕ) := by
      rintro _ ⟨_, ⟨y, rfl, i, c, v, -, q, -⟩, rfl⟩
      obtain ⟨c, a, e, -, t, n⟩ := I.vowed (nameOf y.1).1 (nameOf y.1).2 .three i (by erw [q]; nofun)
      exact ⟨c, by simpa using (List.getElem?_eq_some_iff.1 e).1, by simp only [f, e, n, Option.bind_some, Option.map_some, t]; rfl⟩
    rw [← (Option.some_injective _).encard_image]
    refine (Set.encard_le_encard sub).trans ((Set.encard_image_le ..).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, card_range]
    exact_mod_cast I.cap
  ok D u b c y I := by
    rintro ⟨-, a, e, lead, k, rfl⟩
    exact (I.settled e lead k).2.1
  apart D u b c c' y I := by
    rintro ⟨-, a, e, lead, k, rfl⟩ ⟨-, a', e', lead', k', q⟩
    obtain ⟨-, -, n, ne⟩ := I.settled e lead k
    obtain ⟨-, -, n', ne'⟩ := I.settled e' lead' k'
    obtain ⟨ns, h1, h2⟩ := (I.runs c a e).named ne
    obtain ⟨ns', h1', h2'⟩ := (I.runs c' a' e').named ne'
    obtain ⟨t, rfl⟩ := Prod.mk.inj (h2.symm.trans (n.symm.trans ((congrArg (nameOf ·.1) q).trans (n'.trans h2'))))
    have p : a.party = a'.party := Option.some.inj (lead.symm.trans (t ▸ lead'))
    exact Sum.inl.inj (((I.runs c a e).nonce ns h1).1.symm.trans (p ▸ ((I.runs c' a' e').nonce ns h1').1))
  move x D u b I hx := (h x hx D u b I).mono fun r u' k => ⟨k.1, k.2.1, k.2.2.1, by
    have := k.2.2.2
    obtain ⟨r, D'⟩ := r
    cases x <;> try trivial
    cases r <;> exact this⟩

end MoulinUnaided.EngineWire.PoolNames
