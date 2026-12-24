import Graupel.Keygen.Links.Proof.Own.Net
import Graupel.Keygen.Links.Proof.Own.Tells
/-! # A property of runs that holds from the start on -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Moulin.Engine Classical Finset Function Apart
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G}

theorem leaves_and {Q β : Type} {R : Q → Type} {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
variable (ρ) in
/-- The outputs as a function of the replies after the digest d. -/
def ahead (d : Digest G) : Future G := fun l => told (ρ.lay d.1) ((d.2.map (·.body)).reverse ++ l)
theorem ahead_cons (d : Digest G) (r : Common G) : ahead ρ (d.1, r :: d.2) = fun l => ahead ρ d (r.body :: l) := by
  funext l; simp [ahead]
variable (ρ) in
structure Sound (a : Run G) : Prop where
  honest : a.party ∉ G.C
  waits : Apart.Waits a.dg.2.length a
  idle : a.kept.isSome → a.wait = none
  bare : Bare a.dg.1 → a.dg.2.map bare = a.dg.2
  tells : Bare a.dg.1 → ∀ e f, a.wait = some (e, f) → e ≠ some .four ∧ ∀ r, r.g = 0 → Tells Fixed (fun l => ahead ρ a.dg (r.body :: l)) (f r)
  kept : Bare a.dg.1 → ∀ k ∈ a.kept, Fixed (ahead ρ a.dg) k
theorem settles (l : List (Run G)) (c : ℕ) (a : Run G) {k} {p : Moulin.Engine.Steps G (Moulin.Engine.Kept G)} (hp : Shape a.dg.2.length k p.run)
    (ht : Bare a.dg.1 → Tells Fixed (ahead ρ a.dg) p) (hh : a.party ∉ G.C) (hb : Bare a.dg.1 → a.dg.2.map bare = a.dg.2) (hk : a.kept = none) :
    Leaves (fun r => ∃ b, r.2.runs = l.set c b ∧ b.party = a.party ∧ b.dg = a.dg ∧ Sound ρ b ∧ (r.1 = none → b.wait = none ∧ b.kept = none) ∧
      (r.1.isSome → let e := r.2.tags.head?.map (·.echo); (e = some .final ↔ b.kept.isSome) ∧ (Bare a.dg.1 → e ≠ some .four)))
      (ofCoins (World.settle (F := F) (real ρ s) ⟨l, [], [], []⟩ c a p)) := by
  rw [World.settle, ofCoins_seq]
  refine leaves_bind (leaves_and (hp.leaves _) (P' := fun r => Bare a.dg.1 → Next (fun φ x => ∀ y ∈ x, Fixed φ y) (ahead ρ a.dg) r) ?_) ?_
  · by_cases h : Bare a.dg.1
    exacts [leaves_mono ((ht h).leaves _) fun _ q _ => q, leaves_all _ fun _ q => absurd q h]
  rintro ((_ | kept) | ⟨m, f⟩) ⟨h, h'⟩
  · exact ⟨_, rfl, rfl, rfl, ⟨hh, nofun, fun _ => rfl, hb, fun _ => nofun, fun _ _ e => by simp [hk] at e⟩, fun _ => ⟨rfl, hk⟩, nofun⟩
  · show ∃ b, _
    rw [if_neg (show ¬ (real (F := F) ρ s).stops a kept from id)]
    exact ⟨_, rfl, rfl, rfl, ⟨hh, nofun, fun _ => rfl, hb, fun _ => nofun, fun q => h' q⟩, nofun, fun _ => ⟨by simp, fun _ => by simp⟩⟩
  · refine ⟨_, rfl, rfl, rfl, ⟨hh, ?_, fun e => by simp [hk] at e, hb, fun q _ _ e => by cases e; exact h' q, fun _ _ e => by simp [hk] at e⟩,
      nofun, fun _ => ?_⟩
    · rintro _ _ ⟨⟩
      refine ⟨h.1, fun e => ?_, _, h.2.2⟩
      rcases e' : m.echo with _ | x
      exacts [rfl, absurd e (h.2.1 x e').2.2]
    · have sub {e} (q : (((m.echo.filter fun x : Echo => a.party ∈ x.senders a.dg.1).toList.map
          (⟨a.party, ·, a.dg, m.dealing, m.coin⟩ : Echo → Moulin.Engine.Tag G) ++ []).head?.map Moulin.Engine.Tag.echo) = some e) : m.echo = some e := by
        rcases e' : m.echo with _ | x <;> simp [e', Option.filter] at q ⊢
        exact q.2
      exact ⟨⟨fun q => absurd rfl (h.2.1 _ (sub q)).2.1, fun e => by simp [hk] at e⟩, fun q e => (h' q).1 (sub e)⟩
theorem starts (hρ : ρ.Ok) (j t W) (h : Parties G) : Leaves (fun r => r.2.runs = h.runs ∨ ∃ b, r.2.runs = h.runs ++ [b] ∧ Sound ρ b)
    (ofCoins (parties (F := F) ρ s (.start j t W) h)) := by
  rw [parties, Parties.run, ofCoins_fmap, answer]
  refine leaves_map (iteInduction (motive := fun p => Leaves _ (ofCoins p)) (fun c => ?_) fun _ => Or.inl rfl)
  rw [ofCoins_seq]
  refine leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) ?_
  rintro (x | _) -
  swap; · exact Or.inl rfl
  refine leaves_mono (settles (k := 0) _ _ ⟨j, (t, []), x, 0, none, 0, none, none⟩ ?_ (fun q => ?_) (mem_sdiff.1 c.2.1).2 (fun _ => rfl) rfl)
    fun r ⟨b, e, _, _, q, _⟩ => .inr ⟨b, by simpa using e, q⟩
  · split_ifs
    exacts [(shapes G ρ _ t j hρ c.1).1 x, (shapes G ρ _ t j hρ c.1).1 x, (shapes G ρ s t j hρ c.1).2 _]
  · have := tells_party (D := scene ρ { s with W := W } t) (j := j) x q.1 (hρ t c.1).lists
    split_ifs with _ o
    exacts [this, this, absurd (q.2 ▸ mem_univ j) o]
theorem steps {c r held v y} {h : Parties G} {a} (ha : h.runs[c]? = some a) (hw : a.wait.isSome) (S : Sound ρ a) (hr : Bare a.dg.1 → bare r = r) :
    Leaves (fun u => ∃ b, u.2.runs = h.runs.set c b ∧ b.party = a.party ∧ b.dg = (a.dg.1, r :: a.dg.2) ∧ Sound ρ b ∧
      (u.1 = none → b.wait = none ∧ b.kept = none) ∧ ∀ m ∈ u.1, (m.echo = some .final ↔ b.kept.isSome) ∧ (Bare a.dg.1 → m.echo ≠ some .four))
      (ofCoins (parties (F := F) ρ s (.step c r held v y) h)) := by
  obtain ⟨⟨e, f⟩, hw⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨-, -, k, hk⟩ := S.waits e f hw
  have idle : a.kept = none := by_contra fun q => by simp [S.idle (Option.isSome_iff_ne_none.2 q)] at hw
  simp only [parties, ha, hw, Parties.run]
  rw [ofCoins_fmap]
  refine leaves_map (leaves_mono (settles h.runs c _ (hk _) (fun q => ?_) S.honest (fun q => ?_) idle) fun u ⟨b, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨b, h1, h2, h3, h4, fun q => h5 (by simpa using q), fun m q => ?_⟩)
  · rw [ahead_cons]; exact (S.tells q e f hw).2 ⟨r.body, _, _, _, _, _⟩ (if_neg (S.tells q e f hw).1)
  · exact congrArg₂ List.cons (hr q) (S.bare q)
  · obtain ⟨x, o, rfl⟩ := Option.map_eq_some_iff.1 q
    exact h6 (by rw [o]; rfl)
theorem sounding : Sounding := fun G ρ hρ => ⟨Sound ρ, Sound.honest, fun S e l => (S.waits _ _ e).1.2 l, Sound.idle, Sound.bare,
  fun {a} S q k e => by
    obtain ⟨i, o⟩ := S.kept q k e
    refine ⟨by_contra fun l => ?_, i, fun b S' d k' e' => (congrFun (S'.kept (d ▸ q) k' e').2 []).symm.trans (d ▸ congrFun o [])⟩
    rw [← congrFun o [], ahead] at i
    rcases d : a.dg.2 with _ | ⟨_, _ | _⟩ <;> simp [d, told] at i l,
  fun F s j t W h => leaves_mono (leaves_and (Graupel.Keygen.Links.Effects.start ρ s j t W h) (starts hρ j t W h)) fun r ⟨p, q⟩ =>
    p.imp_right fun ⟨i, a, e, x⟩ => ⟨i, a, e, x.1, x.2.1, x.2.2, by
      rcases q with q | ⟨b, q, S⟩
      · simpa using e.symm.trans q
      · obtain rfl : a = b := by simpa using e.symm.trans q
        exact S⟩,
  fun _ _ _ _ _ _ _ _ _ => steps⟩
end MoulinUnaided.EngineWire.Probed
