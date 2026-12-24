import MoulinHelped.Adaptive.Proof.LinkMatchDead
/-! # A member of the family takes the place of the state -/
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags (Elt)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {C C' : Crowd G} {h h' : Held G} {Φ Φ' Φ'' : Fam G} {u u' u'' : Noise G}
  {p q : Passed' G} {γ : Gap G} {n : Notes G} {l : List Box.KeyState} {tk : ℕ → Elt} {pin pin' : ℕ → Option (Elt × Elt)} {no : ℕ}

theorem member_add (e : ∀ m, Φ''.pre u'' m = Φ.pre u m + Φ'.pre u' m) (z : World G × Held G) : Φ'.member u' (Φ.member u z) = Φ''.member u'' z := by
  obtain ⟨w, h⟩ := z
  refine Prod.ext ((Tags.world_world ..).trans (Tags.world_congr fun m _ => (e m).symm)) ?_
  show Fam.held (Fam.world w Φ u) Φ' u' (Fam.held w Φ u h) = Fam.held w Φ'' u'' h
  have r : (h.s.runs.map (Fam.gap w Φ u).run).map (Fam.gap (Fam.world w Φ u) Φ' u').run = h.s.runs.map (Fam.gap w Φ'' u'').run := by
    refine (List.map_map ..).trans (List.map_congr_left fun a _ => congrArg (fun o => ({ a with own := (a.own.1, o) } : OnlineRun G)) ?_)
    simp only [Tags.Gap.run, Fam.gap, Fam.world, Tags.taskAt_world, e, Pi.add_apply]
    split_ifs
    · rw [add_assoc, ← Tags.fill_add, add_zero]
    · rw [add_zero]
  have b : (h.buf.map (Φ.entry u)).map (Φ'.entry u') = h.buf.map (Φ''.entry u'') := by
    refine (List.map_map ..).trans (List.map_congr_left fun x _ => congrArg (fun o => ({ x with out := o } : Entry G)) ?_)
    rw [e, Pi.add_apply, Fam.trim_add, ← add_assoc]; rfl
  simp only [Fam.held, Fam.state_eq, r, b]
theorem Hides.side {γ : Party G → OutputShares} {x} (H : @Hides _ ⟨tk, pin⟩ G g w s C γ x l) (e : pin' C.no = pin C.no) :
    @Hides _ ⟨tk, pin'⟩ G g w s C γ x l := by
  unfold Hides at H ⊢
  rcases ht : C.t with _ | _ | _ <;> rw [ht] at H
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := H
    exact @HidesMake.mk _ ⟨tk, pin'⟩ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · exact H
  · obtain ⟨o1, o2, σ, h1, h2, h3⟩ := H
    exact @HidesHand.mk _ ⟨tk, pin'⟩ _ _ _ _ _ _ _ _ o1 o2 ⟨σ, h1, h2, h3.imp_right fun y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, by
      show (pin' C.no).elim _ _; rw [e]; exact y.2.2.2.2⟩⟩
theorem later_member : h.s.Later (Fam.held w Φ u h).s :=
  ⟨fun _ hb => ⟨_, List.mem_map_of_mem (f := (Fam.gap w Φ u).run) hb, rfl, rfl, id⟩, fun _ => id, fun _ => id, fun _ _ => id, rfl⟩
/-- The gap to the simulator's side, seen from a member. -/
def wider (γ : Gap G) (w : World G) (Φ : Fam G) (u : Noise G) : Gap G := ⟨fun m j => γ m j + (Fam.gap w Φ u).post m j, γ.extra, γ.notes, γ.drawn⟩

section
variable (W : Well w g h.s ds) (z : ∀ m ≠ no, Φ.pre u m = 0)
include W
theorem crowd_back (hC : C' ∈ (Fam.world w Φ u).crowds ds) : ∃ C, (w.crowds ds)[C.no]? = some C ∧ C' = moved (Φ.pre u C.no) C := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hC
  rw [Fam.crowds W.owes] at hm
  obtain ⟨C, h1, rfl⟩ := Option.map_eq_some_iff.1 hm
  exact ⟨C, W.tidy.at_no h1, W.tidy.no_eq h1 ▸ rfl⟩
include z
theorem crowd_same {m : ℕ} (hC : (w.crowds ds)[m]? = some C) (ne : m ≠ no) : ((Fam.world w Φ u).crowds ds)[m]? = some C := by
  rw [Fam.crowd W.owes hC, z m ne, moved_zero]
omit W in
theorem wider_same {m : ℕ} (ne : m ≠ no) : wider γ w Φ u m = γ m := funext fun j => by
  show γ m j + (Fam.gap w Φ u).post m j = _
  rw [Fam.post_of_pre (z m ne), Pi.zero_apply, add_zero]
variable (M : Members g w ds Φ h) (hC : (w.crowds ds)[no]? = some C) (hand : C.t matches .reshare ..)
include hC hand
omit W z in
theorem batch_ne {m : ℕ} (h' : (w.crowds ds)[m]? = some C') (hb : C'.t matches .batch ..) : m ≠ no := fun e => by
  obtain rfl := Option.some.inj ((e ▸ h').symm.trans hC)
  revert hb hand; cases C'.t <;> simp
include M
theorem joined_member (J : @Joined _ ⟨tk, pin⟩ G g w h.s ds p γ l) (e : ∀ m ≠ no, pin' m = pin m)
    (H : @Hides _ ⟨tk, pin'⟩ G g (Fam.world w Φ u) (Fam.held w Φ u h).s (moved (Φ.pre u no) C) (wider γ w Φ u no) (γ.extra no) l) :
    @Joined _ ⟨tk, pin'⟩ G g (Fam.world w Φ u) (Fam.held w Φ u h).s ds p (wider γ w Φ u) l := by
  obtain ⟨j1, j2, j3, j4, j5⟩ := @Joined.grow _ ⟨tk, pin⟩ _ _ _ _ _ _ _ _ _ J (later_member (w := w) (Φ := Φ) (u := u)) fun _ _ _ _ x _ => .inl x
  refine @Joined.mk _ ⟨tk, pin'⟩ _ _ _ _ _ _ _ _ (j1.trans Fam.rids.symm) (fun m D C₁ y hD h₁ hy j hj fresh => ?_) (fun C₁ h₁ => ?_)
    (by rw [Fam.length, Fam.world, Tags.world_of]; exact j4) fun of k hk => ?_
  · rw [Fam.crowds W.owes] at h₁
    obtain ⟨C₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain rfl := W.tidy.no_eq h₂
    refine (j2 _ D C₂ y hD h₂ hy j hj fresh).trans ?_
    show _ = C₂.E j + _ - (γ C₂.no j + (Fam.gap w Φ u).post C₂.no j)
    rw [M.post_eq W.owes h₂ hj, add_sub_add_right_eq_sub]
  · obtain ⟨C₂, h₂, rfl⟩ := crowd_back W h₁
    by_cases c : C₂.no = no
    · obtain rfl := Option.some.inj ((c ▸ h₂).symm.trans hC)
      exact c ▸ H
    · rw [z _ c, moved_zero, wider_same z c]
      letI : Side := ⟨tk, pin'⟩
      exact ((j3 C₂ (List.mem_of_getElem? h₂)).side (e _ c)).parted fun _ _ _ => id
  · obtain ⟨⟨b1, b2⟩, sg, O, o1, o2⟩ := j5 of k hk
    refine ⟨⟨Fam.length (w := w) (Φ := Φ) (u := u) ▸ b1, b2.trans_eq (congrArg _ (countP_fst _ (fun x y e => by rw [e]) Fam.rids.symm))⟩, sg, O, o1,
      fun x hx => ?_⟩
    obtain ⟨h1, C₁, h₁, hb, h2⟩ := o2 x hx
    exact ⟨h1, C₁, crowd_same W z h₁ (batch_ne hC hand h₁ hb), hb, h2⟩
omit M
theorem noted_member (N : Noted g w h.s ds p q γ n l) : Noted g (Fam.world w Φ u) (Fam.held w Φ u h).s ds p q (wider γ w Φ u) n l := by
  have Y := N.sided.rise (s' := (Fam.held w Φ u h).s) (γ' := wider γ w Φ u) rfl .refl ⟨rfl, rfl⟩
  refine ⟨N.rids.trans Fam.rids.symm, N.len.trans Fam.length.symm, fun C₁ h₁ => ?_, ⟨by rw [crowds_length, ← crowds_length (w := w)]; exact Y.extra,
    fun C₁ h₁ S key K ht => ?_, fun d hd => ?_⟩, N.sent, N.sums, N.extra⟩
  · obtain ⟨C₂, h₂, rfl⟩ := crowd_back W h₁
    obtain ⟨y, hy, ω, hω, x, hx, x', hx', R⟩ := N.recs C₂ (List.mem_of_getElem? h₂)
    refine ⟨y, hy, ω, hω, x, hx, x', hx', fun j hj fresh => R.due j hj fun b hb => fresh ((Fam.gap w Φ u).run b) (List.mem_map_of_mem (f := (Fam.gap w Φ u).run) hb), fun hb => ?_⟩
    have c := batch_ne hC hand h₂ hb
    rw [z _ c, moved_zero, wider_same z c]; exact R.secret hb
  · obtain ⟨C₂, h₂, rfl⟩ := crowd_back W h₁
    rw [z _ (batch_ne hC hand h₂ (by rw [show C₂.t = _ from ht])), moved_zero] at ht ⊢
    exact Y.noted C₂ (List.mem_of_getElem? h₂) S key K ht
  · obtain ⟨C₂, h₂, un⟩ := Y.known d hd
    exact ⟨_, List.mem_of_getElem? (Fam.crowd W.owes (crowd_at h₂)), un⟩
theorem buffered_member (B : Buffered g w ds q h h') : Buffered g (Fam.world w Φ u) ds q (Fam.held w Φ u h) h' := by
  refine ⟨List.forall₂_map_left_iff.2 (B.waits.imp fun e e' y => ?_), B.used,
    List.pairwise_map.2 B.apart, fun b hb => ?_, ⟨B.ghosts.1, fun a ha => ?_⟩, B.lost⟩
  · obtain ⟨m, j, d, D, x, x', h1, h2, h3, h4, h5, h6⟩ := y
    refine ⟨m, j, d, D, (x.1, x.2 + Φ.pre u m), x', h1, (Tags.world_get ..).trans (by rw [h2]; rfl), h3, ?_, ?_, h6⟩
    · rw [h4, Fam.entry_trim, Fam.world, Tags.world_of, add_assoc]; rfl
    · rw [h5, Fam.world, Tags.world_of]
  · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    obtain ⟨i, hi, e, he, e1, e2⟩ := B.came b₀ hb₀
    exact ⟨i, hi, Φ.entry u e, (List.getElem?_map ..).trans (by rw [he]; rfl), e1, e2⟩
  · obtain ⟨C₁, h₁, un, sh⟩ := B.ghosts.2 a ha
    by_cases hb : C₁.t matches .batch ..
    · obtain ⟨h1, h2, h3⟩ := sh hb
      exact ⟨C₁, crowd_same W z h₁ (batch_ne hC hand h₁ hb), un, fun _ => ⟨h1, fun k hk => (h2 k hk).imp_left fun ⟨i, x⟩ => ⟨i, x.more fun _ => id⟩,
        fun b hb => (h3 b hb).imp_left fun ⟨i, x⟩ => ⟨i, x.more fun _ => id⟩⟩⟩
    · exact ⟨_, Fam.crowd W.owes h₁, un, (absurd · hb)⟩
end
theorem down_member : @State.down _ ⟨tk, pin'⟩ G (Fam.held w Φ u h).s (wider γ w Φ u) l = @State.down _ ⟨tk, pin⟩ G h.s γ l := by
  have r : (h.s.runs.map (Fam.gap w Φ u).run).map (·.less (wider γ w Φ u)) = h.s.runs.map (·.less γ) :=
    (List.map_map ..).trans (List.map_congr_left fun a _ => congrArg (fun o => ({ a with own := (a.own.1, o) } : OnlineRun G))
      (add_sub_add_right_eq_sub ..))
  rw [Fam.held_s]
  simp only [State.down, r]; rfl
end MoulinHelped.Adaptive.Link
