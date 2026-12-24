import MoulinUnaided.Proof.Whole.Channels.LateNetLawful
import MoulinUnaided.Proof.Whole.Channels.LateNetWent
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}

section
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {b b' : Book G It} {v v' : View G It}
def Book.Owns (b : Book G It) (ρ : Sid) : Prop := ∃ c, b.rid c = some ρ
theorem Book.Owns.mono (le : b.Le b') {ρ} (h : b.Owns ρ) : b'.Owns ρ := let ⟨c, h⟩ := h; ⟨c, le.rid c ρ h⟩
theorem owns_of_root {d w} (h : b.root d = some w) : b.Owns d.1 ∧ w.2 = d.1 := by
  unfold Book.root at h
  split_ifs at h with h'
  cases h
  exact ⟨⟨_, h'.choose_spec.2⟩, rfl⟩
theorem owns_of_gate (hs : b.Sound A nb B) {g} (h : g ∈ b.gates) : b.Owns g.rid := let ⟨_, _, c, h, _⟩ := hs.gates g h; ⟨c, h⟩
theorem owns_of_key (hs : b.Sound A nb B) {k n d} (h : b.Key A B k n d) : b.Owns d.1 := by
  obtain ⟨g, hg, -, -, rfl⟩ := h
  exact owns_of_gate hs (g := g) (List.mem_of_getElem? hg)
def Book.Rooted (b : Book G It) : Prop := ∀ y ∈ b.sent, b.Owns y.hold.rid
theorem Noting.rooted {o N x n} (h : Noting A B b v v' o N x n) (hb : b.Rooted) : n.2.Rooted := by
  have le := h.le
  suffices ∀ y ∈ n.2.sent, y ∈ b.sent ∨ b.Owns y.hold.rid ∨ n.2.Owns y.hold.rid from fun y hy =>
    (this y hy).elim (fun h => (hb y h).mono le) (·.elim (·.mono le) id)
  have pad (w) : ∀ y ∈ (b.pad A B w).2.sent, y ∈ b.sent := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact fun _ => id
  cases h with
  | first c =>
    exact fun z hz => (List.mem_cons.1 hz).elim (fun e => .inr (.inr (e ▸ ⟨c, Function.update_self ..⟩))) .inl
  | next c r ns held y d e d' e' ρ n x _ _ _ _ h1 =>
    rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨k, _, _, e⟩ <;> rw [e]
    · exact fun _ => .inl
    exact fun z hz => (List.mem_cons.1 hz).elim (fun e => .inr (.inl (e ▸ ⟨c, h1⟩))) .inl
  | opened | turned => exact fun y hy => .inl (pad _ y hy)
  | told r j x y e m h1 =>
    exact fun z hz => (List.mem_cons.1 hz).elim (fun e => .inr (.inl (e ▸ ⟨_, (of_through h1).2.1.trans (congrArg _ (holds_rid ..).symm)⟩))) .inl
  | took r j l g last y _ h1 _ e =>
    subst e
    exact fun z hz => (List.mem_cons.1 hz).elim (fun e => .inr (.inl (e ▸ ⟨_, (of_through h1).2.1.trans (congrArg _ (holds_rid ..).symm)⟩))) .inl
  | _ => exact fun _ => .inl
theorem Noting.started_run {o N x n} (h : Noting A B b v v' o N x n) : ∀ y ∈ n.2.runs, y ∈ b.runs ∨ ∃ j name, x = .start j y.task name := by
  cases h with
  | started j t name => exact fun y hy => (List.mem_append.1 hy).imp_right fun h => ⟨j, name, by rw [List.mem_singleton.1 h]⟩
  | next c r ns held y d e d' e' ρ n x =>
    rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e] <;> exact fun _ => .inl
  | opened | turned => rcases pad_cases (A := A) (B := B) (b := b) _ with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact fun _ => .inl
  | took _ _ _ _ _ _ _ _ _ e => subst e; exact fun _ => .inl
  | _ => exact fun _ => .inl
end
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {Good : Λ.σ → Prop} {view : Λ.σ → View G It}
  {Has : Λ.σ → Party G → Digest G → Prop}
theorem owns_of_stored {b : Book G It} (hs : b.Sound A nb B) {s n d} (h : b.stored A B s n d ≠ none) : b.Owns d.1 := by
  unfold Book.stored at h
  split_ifs at h with h'
  exacts [owns_of_key hs h'.choose_spec, (h rfl).elim]
theorem owns_of_wave {x off} {z : (Book G It × Λ.σ) × Tab Λ.V} (hs : z.1.1.Sound A nb B) {r}
    (hr : r ∈ (passing (B := B) A nb view x off z).support) {n d} (e : r.1.2 = .wave n d) : z.1.1.Owns d.1 := by
  rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, -, N, rfl⟩
  · cases e
  rcases ht : trip B y (view o.2.1) o.1 with _ | u
  · exact absurd e ((note_pad hd).2 ht n d)
  · exact owns_of_key hs (key_of_pad (((note_pad (N := N) hd).1 u ht).1 ▸ e))
theorem noting_of_passing {x off} {z : (Book G It × Λ.σ) × Tab Λ.V} {r} (hr : r ∈ (passing (B := B) A nb view x off z).support) :
    ∃ v v' o N, Noting A B z.1.1 v v' o N x (r.1.2, r.2.1.1) := by
  rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, -, N, rfl⟩
  exacts [⟨view z.1.2, view z.1.2, none, 0, .idle _⟩, ⟨_, _, _, _, noting ..⟩]

theorem lawful_ghost (hG : G.Ok) (hS : Splits A B) (hB : B.Lawful Λ Good view Has) :
    Lawful (Pairwise.below (game A nb Λ B)) 0 (ghost (I := I) A nb B Good view Has) := by
  have still {b s T T'} (hz : Fine A nb B Good Has b s) : (ghost (I := I) A nb B Good view Has).Still ((), (b, s), T) ((), (b, s), T') :=
    ⟨⟨hz, fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun r hr => ?_, fun x z hz r hr => ?_, fun x t n π r z hz => ?_, fun x z hz r hr => ?_,
    fun x off ⟨_, ⟨b, s⟩, T⟩ a hz ha o ho => ?_, fun x z hz hx r hr => ?_, fun x off ⟨_, ⟨b, s⟩, T⟩ a hz ha => ?_,
    fun x t n π π' o h => ?_, fun x t n π o => ?_, fun x off ⟨_, ⟨b, s⟩, T⟩ a hz ha o ho _ n d e π => ?_⟩
  · have e : distM 0 (Pairwise.below (game A nb Λ B)).init = (distM 0 (Pairwise.below Λ).init).map fun r => (r.1, (.empty, r.2.1), r.2.2) := by
      simp only [Pairwise.below, Bridge.lawM_ofLaw, Hop.raise_map, lazyT_map, PMF.map_comp]; rfl
    rw [e] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨h1, -, h3⟩ := hB.init r' hr'
    exact ⟨⟨h1, sound_empty, nofun, fun g L h => (h (h3 g L)).elim⟩, fun _ => ⟨rfl, rfl, nofun⟩, nofun,
      fun _ _ => dif_neg fun ⟨_, _, h, _⟩ => nomatch h⟩
  · exact (lost_stays hB _ x z r (of_below hr)).lost hz
  · simp only [ghost, Sight.tabled, sight]
    split <;> exact hz
  · have : r ∈ (run (game A nb Λ B) ((fun y : Book G It × View G It => y.1.aim A B y.2 x) <$> Coin.call Call.book) z.2).support := hr
    rw [run_map, run_call, law_book hB, PMF.pure_map] at this
    cases (PMF.mem_support_pure_iff _ _).1 this
    exact (Classical.em _).imp_right fun hl => ⟨still hz, rfl, fun a ha => aimed hG hz.sound hl ha⟩
  · rw [goes_eq hB] at ho
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    cases ha
    refine (Classical.em _).imp_right fun hl => ?_
    rcases of_passing hr with ⟨-, rfl⟩ | ⟨y, hd, o, ho', N, rfl⟩
    · exact went_plain (m := (.nothing, b)) (o := (none, s, T)) hG ⟨(still hz).1, fun _ _ => .inl rfl, hz, hl⟩ rfl rfl rfl nofun nofun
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
    · rcases o.2.2.1.1.step with _ | ⟨j, g, L⟩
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
    rcases pads_step (N := N) hB hz hd ho' with ⟨-, h⟩ | ⟨⟨j, g, L⟩, -, -, h1, -, π₁, h2, h3, m, h4, h5⟩
    · exact absurd e ((note_pad hd).2 h n d)
    have hk := key_of_pad (h1 ▸ e)
    have hs := (hz.step (N := N) hB hd ho').sound
    rw [h1, pad_key hk] at hs ⊢
    refine ⟨fun _ => ⟨merge a.task π π₁, ?_, fun _ _ h h' h'' => (if_pos ⟨h, h', h''⟩).symm⟩, fun π₀ h0 hπ => ?_⟩
    · refine (stored_eq hS hs (k := (g, L)) hk).trans ?_
      simp only [Sight.fitted, Sight.tabled, sight, show B.pads o.2.1 g L = some π₁ from h2, Option.getD_some]
      exact (hB.repads ..).2.2.1
    · cases h3 π₀ ((stored_eq hS hz.sound hk).symm.trans h0)
      simp only [Sight.fitted, Sight.tabled, sight, show B.pads o.2.1 g L = some π₁ from h2, Option.getD_some, merge_alike hπ,
        merge_self, show B.repad g L j π₁ o.2.1 = _ from h5, show o.1 = some m from h4]
end MoulinUnaided.Whole.DigestLayer
