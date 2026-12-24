import MoulinUnaided.Proof.Shared.NetBase
import MoulinUnaided.Proof.Shared.NetBook
import MoulinUnaided.Proof.Whole.Channels.LateNetLawful
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {S : Says G It} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop} {b : Book G It} {s : Λ.σ} {T : Tab Λ.V}

variable (hB : B.Lawful Λ Good view Has)
include hB
theorem goes_eq (x off) (z : Unit × (Book G It × Λ.σ) × Tab Λ.V) : (net (I := I) A S B).goes (Pairwise.below (game A S nb Λ B)) 0 x off z =
    (passing A S nb view x off z.2).map fun r => (r.1, (), r.2) := by
  rw [Net.goes]
  show PMF.map _ (run (game A S nb Λ B) ((·, ()) <$> Coin.call (Call.pass x off)) z.2) = _
  rw [run_map, run_call, law_pass hB, PMF.map_comp]; rfl
theorem lost_stays (last x) (z : (Book G It × Λ.σ) × Tab Λ.V) : ∀ r ∈ ((atop A S nb Λ B last).law x z).support, z.1.1.1.Le r.2.1.1.1 := by
  intro r hr
  cases x with
  | pass x off =>
    rw [law_pass hB] at hr
    rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, -, o, -, N, rfl⟩
    exacts [.refl _, note_le ..]
  | book => rw [law_book hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; exact .refl _
  | free x => rw [law_free hB last x z r hr]; exact .refl _
theorem fresh_holds (hS : Splits A B) (hz : Fine A nb B Good Has b.1 s) {x off a} (ha : aim A B S b (view s) x = some a) :
    let P := (passing A S nb view x off ((b, s), T)).map fun r => (r.1, (), r.2)
    P = P.bind fun o => ((ghost (I := I) A S nb B Good view Has).drew ((), (b, s), T) o.1.2).elim (.pure o) fun n =>
      (unif _).map ((sight (I := I) A S B).tabled.fitted x a.task n · o) := by
  intro P
  rcases hd : b.1.deed A B nb (view s) off x.bare with _ | y
  · simp only [P, passing, hd, Option.elim_none, PMF.pure_map, PMF.pure_bind]; rfl
  simp only [P, passing, hd, Option.elim_some, PMF.map_bind, PMF.bind_bind, PMF.map_comp, PMF.bind_map]
  by_cases hx : ∃ c, x = .gate c
  · obtain ⟨c, rfl⟩ := hx
    obtain ⟨z, ρ, h', h1, h2, -, h4, rfl, h5⟩ := of_deed_gate hd
    cases ha.symm.trans h5
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 h4
    have := hB.gate h' (A.of (A.sid ρ)) (s, T) hz.good w hw (Classical.arbitrary _)
    rw [e, (of_sees h1).2.2] at this
    conv_lhs => rw [this, PMF.bind_bind]
    refine congrArg _ (funext fun ⟨o, s', T'⟩ => ?_)
    cases o <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true, PMF.pure_bind, PMF.bind_map,
      note, Turn.bare, Prod.map, id, Book.note, h1, h2, Function.comp_def, Option.bind_none, Option.bind_some, Option.map_some, Option.getD_none, Option.getD_some,
      map_fun_const, PMF.bind_const, Ghost.drew, Option.elim_none, Option.elim_some]
    exact congrArg₂ PMF.map rfl (by convert rfl)
  let φ (r : Option B.Out × Λ.σ × Tab Λ.V) :=
    (moved B.wave y (view r.2.1).waves).filter fun w => r.1.any B.padded ∧ B.pads s w.2.1 w.2.2 = none
  have := keeps_part _ _ φ (fun w => ∃ w' ∈ w, ∃ n d, b.1.Key A B (w'.2.1, w'.2.2) n d) (hB.fresh y (s, T) a.task hz.good) fun r r' h => by
    rcases e : φ r with _ | ⟨j, g, L⟩ <;> simp only [φ] at e <;> simp only [e] at h
    · cases (PMF.mem_support_pure_iff _ _).1 h; exact e
    · obtain ⟨π, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
      simp only [φ, (hB.repads r.2.1 g L j _).2.1, e1, Option.any_some,
        (hB.repads r.2.1 g L j _).2.2.2, Option.filter_some, (of_decide_eq_true e2).2, and_self, decide_true, if_true]
  conv_lhs => rw [this, PMF.bind_bind]
  refine Moulin.Base.bind_congr_support fun r hr => ?_
  split_ifs with h
  · obtain ⟨⟨j, g, L⟩, e, n, d, hk⟩ := h
    obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨e2, e3⟩ := of_decide_eq_true e2
    have nt (o : Option B.Out) (v' : View G It) (h1 : o.any B.padded) (h2 : v'.waves = (view r.2.1).waves) (N) :
        note A B S b (view s) v' o N x = (.wave n d, { b.1 with step := some (j, g, L) }, b.2) :=
      ((note_pad hd).1 (j, g, L) (by simp only [trip, h2, e1, h1, filter_true]; rfl)).trans (congrArg _ (pad_key hk))
    simp only [show φ r = some (j, g, L) from e, φ] at e ⊢
    simp only [e, PMF.bind_map, Function.comp_def, nt r.1 _ e2 rfl, map_fun_const, PMF.bind_const, Ghost.drew, ghost,
      stored_eq hS hz.sound hk, e3, if_true, Option.elim_some, fun π N => nt (some (B.repad g L j π r.2.1).1) (view (B.repad g L j π r.2.1).2)
        (hB.repads r.2.1 g L j π).2.2.2 (by rw [(hB.repads r.2.1 g L j π).2.1]) N]
    exact congrArg₂ PMF.map rfl (by convert rfl)
  · rw [PMF.pure_bind]
    refine congrArg _ (funext fun N => ?_)
    have : (ghost (I := I) A S nb B Good view Has).drew ((), (b, s), T) (note A B S b (view s) (view r.2.1) r.1 N x).1 = none := by
      have hn := noting (A := A) (B := B) (b := b.1) (v := view s) (v' := view r.2.1) r.1 N x.bare
      rcases e : (note A B S b (view s) (view r.2.1) r.1 N x).1 with _ | _ | _ | no | ⟨n, d⟩
      any_goals rfl
      · exfalso
        rcases note_cases (A := A) (S := S) (b := b) (v := view s) (v' := view r.2.1) r.1 N x with e' | h'
        swap
        · generalize note A B S b (view s) (view r.2.1) r.1 N x = m at h' e
          cases h' <;> cases e
        replace e : (b.1.note A B (view s) (view r.2.1) r.1 N x.bare).1 = .gated no := by rw [e'] at e; exact e
        replace hx : ¬ ∃ c, x.bare = .gate c := fun ⟨c, h⟩ => hx ⟨c, by cases x <;> cases h; rfl⟩
        generalize b.1.note A B (view s) (view r.2.1) r.1 N x.bare = m at hn e
        generalize x.bare = x' at hn hx
        cases hn with
        | gated => exact hx ⟨_, rfl⟩
        | next c r ns held y d e d' e' ρ n x => rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e' | ⟨_, _, _, e'⟩ <;>
            rw [e'] at e <;> cases e
        | opened | turned => rcases pad_cases (A := A) (B := B) (b := b.1) _ with e' | ⟨_, _, _, _, _, e'⟩ <;> rw [e'] at e <;> cases e
        | _ => cases e
      · rcases ht : trip B y (view r.2.1) r.1 with _ | w
        · exact absurd e ((note_pad hd).2 ht n d)
        have hk := key_of_pad (A := A) (B := B) (b := b.1) (w := w) (n := n) (d := d) (by rw [(note_pad (N := N) hd).1 w ht] at e; exact e)
        refine if_neg fun h0 => h ⟨w, Option.filter_eq_some_iff.2 ⟨(Option.filter_eq_some_iff.1 ht).1, decide_eq_true
          ⟨(Option.filter_eq_some_iff.1 ht).2, (stored_eq hS hz.sound hk).symm.trans h0⟩⟩, n, d, hk⟩
    simp only [Function.comp_apply, this, Option.elim_none]
theorem lawful_ghost (hG : G.Ok) (hS : Splits A B) :
    Lawful (Pairwise.below (game A S nb Λ B)) 0 (ghost (I := I) A S nb B Good view Has) := by
  have still {b : Book G It} {s T T'} (hz : Fine A nb B Good Has b.1 s) : (ghost (I := I) A S nb B Good view Has).Still ((), (b, s), T) ((), (b, s), T') :=
    ⟨⟨hz, fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun r hr => ?_, fun x z hz r hr => ?_, fun x t n π r z hz => ?_, fun x z hz r hr => ?_,
    fun x off ⟨_, ⟨b, s⟩, T⟩ a hz ha o ho => ?_, fun x z hz hx r hr => ?_, fun x off ⟨_, ⟨b, s⟩, T⟩ a hz ha => ?_,
    fun x t n π π' o h => ?_, fun x t n π o => ?_, fun x off ⟨_, ⟨b, s⟩, T⟩ a hz ha o ho _ n d e π => ?_⟩
  · have e : distM 0 (Pairwise.below (game A S nb Λ B)).init = (distM 0 (Pairwise.below Λ).init).map fun r => (r.1, ((.empty, fun _ => []), r.2.1), r.2.2) := by
      simp only [Pairwise.below, Bridge.lawM_ofLaw, Hop.raise_map, lazyT_map, PMF.map_comp]; rfl
    rw [e] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨h1, -, h3⟩ := hB.init r' hr'
    exact ⟨⟨h1, sound_empty, nofun, fun g L h => (h (h3 g L)).elim⟩, fun _ => ⟨rfl, rfl, nofun⟩, nofun,
      fun _ _ => dif_neg fun ⟨_, _, h, _⟩ => nomatch h⟩
  · exact (lost_stays hB _ x z r (of_below hr)).lost hz
  · simp only [ghost, Sight.tabled, sight]
    split <;> exact hz
  · have : r ∈ (run (game A S nb Λ B) ((fun y : Book G It × View G It => aim A B S y.1 y.2 x) <$> Coin.call Call.book) z.2).support := hr
    rw [run_map, run_call, law_book hB, PMF.pure_map] at this
    cases (PMF.mem_support_pure_iff _ _).1 this
    exact (Classical.em _).imp_right fun hl => ⟨still hz, rfl, fun a ha => aimed hG hz.sound hl ha⟩
  · rw [goes_eq hB] at ho
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    cases ha
    refine (Classical.em _).imp_right fun hl => ?_
    rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, ho', N, rfl⟩
    · exact went_lift (x := x) <| went_plain (m := (.nothing, b.1)) (o := (none, s, T)) hG ⟨⟨hz, fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl⟩, fun _ _ => .inl rfl, hz, hl⟩ rfl rfl rfl nofun nofun
        (fun _ => ⟨id, .inl⟩) nofun nofun
    · exact went hG hS hB hz hd ho' hl
  · cases x <;> try cases hx
    obtain ⟨_, ⟨b, s⟩, T⟩ := z
    obtain ⟨_, ⟨b', s'⟩, T'⟩ := r
    cases law_free hB _ _ _ _ (of_below hr)
    exact .inr (still hz)
  · rw [goes_eq hB]; exact fresh_holds hB hS hz ha.symm
  · simp only [Sight.fitted, Sight.tabled, sight]
    rcases n with _ | n
    · simp only [merge_alike h]
    · rcases o.2.2.1.1.1.step with _ | ⟨j, g, L⟩
      · rfl
      · simp only [merge_alike h]
  · simp only [Sight.fitted, Sight.tabled, sight, ghost]
    split
    · exact ⟨rfl, rfl, by simp only [hB.regates]⟩
    · exact ⟨rfl, rfl, by simp only [(hB.repads ..).1]⟩
    · exact ⟨rfl, rfl, rfl⟩
  · rw [goes_eq hB] at ho
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, ho', N, rfl⟩
    · cases e
    rcases pads_step (N := N) hB hz hd ho' with ⟨-, h⟩ | ⟨⟨j, g, L⟩, ht, -, -, -, π₁, h2, h3, m, h4, h5⟩
    · exact absurd e ((note_pad hd).2 h n d)
    have h1 := (note_pad (S := S) (N := N) hd).1 _ ht
    have hk := key_of_pad (A := A) (B := B) (b := b.1) (w := (j, g, L)) (n := n) (d := d) (by dsimp only at e; rw [h1] at e; exact e)
    have hs := (fine_step (S := S) (N := N) hB hz hd ho').sound
    rw [h1, pad_key hk] at hs ⊢
    refine ⟨fun _ => ⟨merge a.task π π₁, ?_, fun _ _ h h' h'' => (if_pos ⟨h, h', h''⟩).symm⟩, fun π₀ h0 hπ => ?_⟩
    · refine (stored_eq hS hs (k := (g, L)) hk).trans ?_
      simp only [Sight.fitted, Sight.tabled, sight, Prod.map_apply, show B.pads o.2.1 g L = some π₁ from h2, Option.getD_some]
      exact (hB.repads ..).2.2.1
    · cases h3 π₀ ((stored_eq hS hz.sound hk).symm.trans h0)
      simp only [Sight.fitted, Sight.tabled, sight, Prod.map_apply, show B.pads o.2.1 g L = some π₁ from h2, Option.getD_some, merge_alike hπ,
        merge_self, show B.repad g L j π₁ o.2.1 = _ from h5, show o.1 = some m from h4]
end MoulinUnaided.Whole.DigestLayer.Seeded
