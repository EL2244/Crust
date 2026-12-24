import Graupel.Witness.LastMessage.Claims
import Graupel.Witness.Resharing.Claims
import Graupel.Witness.Resharing.LastMessageLink
/-! # Graupel across resharing: the rule of the later moment decides in both directions -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_all chance_one chance_zero pr_mono forged forged_accepted Dealt Asked plays_stopped plays_within within_stopped)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans}
attribute [local irreducible] rings
theorem unsigned_later {w : Log (scheme F)} {f} (h : Unsigned F .opened w f) : Unsigned F .answered w f := by
  have up {y c r} (u : Finished w y c r) : w.Released y.1 c r := let ⟨_, run, _, _, a, b, _⟩ := u; ⟨c, rfl, run, a, b⟩
  rintro y k l ⟨r, a, enough, all, exact⟩
  exact h y.1 k l ⟨r, a, enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left up))),
    fun c m z => up (all c m z), exact⟩
theorem later : Later := fun _ _ _ F C A => by
  have e (m) : (model F).game C (goal F m) A = (fun x : Prop × Forgery _ × Conf F => x.1 ∧ Unsigned F m x.2.2.log x.2.1) <$>
      ((model F).play C A >>= fun y => (·, y) <$> (model F).valid y.2.log 4 y.1) := by
    simp only [Model.game, goal, Model.forged, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  unfold forge Model.adv
  rw [e, e]
  exact pr_mono _ _ fun _ => .imp_right unsigned_later
variable (F) in
/-- The dealer's output, as the game of signing sees it. -/
def dealtOf (k : Rings L kem) (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) : Dealt :=
  ⟨κ.table, first F κ.table, shares κ a, fun p => (k.2 (0, p.1)).held p.2⟩
theorem in_bad {j : Party} : j ∈ bad C 0 ↔ (0, j) ∈ C :=
  ⟨fun z => let ⟨p, e, c⟩ := (mem_filter.1 z).2; (show p = 0 from Fin.ext e) ▸ c, fun c => mem_filter.2 ⟨mem_univ _, 0, rfl, c⟩⟩
theorem link_start {k : Rings L kem} (m : Matched k) (κ a) :
    Link C (κ.table, k.1) ((dealtOf F k κ a).start F.base (bad C 0)) (start F C k κ a) := by
  have zero {α : Type} {S : Finset α} {β : Type} {c : α → β} {f : β → ℕ} (h : ∀ i, f (c i) = 0) : ((S.toList.map c).map f).sum = 0 := by
    simp [h]
  refine ⟨rfl, (shape_start k κ a).corrupt, fun i => ?_, (shape_start k κ a).short.trans (Nat.zero_le _),
    Eq.trans (b := 0) (by exact zero fun _ => rfl) (Eq.symm (by exact zero fun _ => rfl)), by exact zero fun _ => rfl,
    fun i => ⟨rfl, rfl, by simp only [start, cores, if_true]; rfl, funext fun j => ?_, rfl, rfl, rfl⟩,
    fun _ _ _ _ _ e => by simp [Dealt.start] at e, fun _ _ _ _ _ e => by simp [start] at e, fun _ _ _ _ _ e => by simp [Dealt.start] at e⟩
  · exact ((Graupel.Control.shape_start _).corrupt i).trans in_bad
  · rcases le_total i j with u | u
    · simp only [Dealt.start, Dealt.state, dealtOf, start, min_eq_left u, max_eq_right u]
    · simp only [Dealt.start, Dealt.state, dealtOf, start, min_eq_right u, max_eq_left u, m.2 i j]
theorem countsLate : CountsLate := fun E L kem F C t I msg fits opened many good any has passes lie => by
  have pos := (fits.2 0).1
  have tol : Tolerated C (0 : L.Place) := (card_filter_le ..).trans_lt fits.1
  have fine (j) (m : j ∈ t.signers) : j.val < L.n 0 ∧ j ∉ bad C 0 :=
    ⟨(good j m).1, mt in_bad.1 (good j m).2⟩
  have run (g k κ a l) (m : Matched k) (sub) := Link.plays (g := g) pos _ _ _ (link_start (F := F) (C := C) m κ a)
    ((plays_stopped (msg := msg) (lie := lie) (dealtOf F k κ a) (fun _ => passes ..) fits.1 many fine any has l sub).and
      (plays_within (within_stopped κ.table.pk l) _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial))
  let r (pk : PK) (rid : Digest) : Threshold.Request (types L kem.EK) :=
    ⟨⟨pk, committee 0⟩, t.signers.image (0, ·), msg, .inl (.inr (rid, I))⟩
  have asked (pk rid) : command (.sign (Graupel.Control.request (L.t 0) (L.n 0) pk t rid I msg)) = .sign (r pk rid) := by
    simp only [command, Graupel.Control.request, if_true, r]
  have shape {pub w rid} {W : Conf F} (h : Link C pub w W) (sh : Graupel.Control.Shape pub.1 (bad C 0) 1024
      (Asked (L.t 0) (L.n 0) pub.1.pk t rid I msg t.signers) w.log) :
      Shape pub C 1024 (fun c => c = .other (.inl (.inl t)) ∨ c = .sign (r pub.1.pk rid)) W.log := by
    refine ⟨h.known, h.short.trans sh.short, h.corrupt, fun s n c ⟨_, _, ev⟩ => ?_⟩
    obtain ⟨i, _ | _, _, _, -, e, low⟩ := h.down _ _ _ _ _ ev <;> cases e
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := sh.started _ _ _ ⟨_, _, low⟩
    exacts [.inl rfl, .inr (asked ..)]
  refine ⟨fun j m => chance_one _ fun g => sure_game opened fun k κ a _ ok opens => Plays.bind (run g k κ a _ ok (erase_subset ..)) ?_,
    chance_zero _ fun g => sure_game opened fun k κ a _ ok _ => Plays.bind (run g k κ a _ ok (Subset.refl _)) ?_⟩
  · rintro ⟨c, W⟩ ⟨w, ⟨⟨rid, -, -, -, sh, -⟩, placed⟩, link⟩
    have sh' := shape link sh
    have listed {key h} (l : (model F).Reach W.log true ⟨key, committee 0⟩ h) : h = ⟨key, committee 0⟩ := by
      induction l with
      | first => rfl
      | next _ s ih =>
        subst ih
        obtain ⟨aux, s⟩ := s
        obtain ⟨c, i, -, run, s⟩ := one_of sh' tol s
        obtain u | u := sh'.started _ _ _ s <;> cases u
    have reach {key h} (l : (model F).Line W.log true ⟨key, committee 0⟩ h) : (model F).Reach W.log true ⟨key, committee 0⟩ h := by
      induction l with
      | first => exact .first
      | next _ s _ _ ih => exact .next ih s
    have valid : Sure g ((model F).valid W.log 4 ⟨⟨κ.table.pk, committee 0⟩, msg,
        (forged 0 0 (fun z => g (.inl z)) κ.table.pk msg).sig⟩) id :=
      ⟨forged_accepted (T := 0) (N := 0) (g := fun z => g (.inl z)) (msg := msg) opens, .inl (sh'.pub ▸ rfl),
        fun k l => listed l ▸ few sh' _ tol⟩
    show Sure g (goal F .answered ⟨⟨κ.table.pk, committee 0⟩, msg, (forged 0 0 (fun z => g (.inl z)) κ.table.pk msg).sig⟩ W) id
    refine valid.bind fun _ v => ⟨v, fun y h l => ?_⟩
    rw [listed (reach l)]
    rintro ⟨q, -, enough, all, -⟩
    obtain ⟨i, -, run, _, _, s, -⟩ := one_of sh' tol enough
    obtain u | u := sh'.started _ _ _ s <;> cases u
    obtain ⟨-, _, _, _, -, -, -, ev⟩ := all (0, j) (mem_image_of_mem _ m) ((honest_iff sh' ..).2 (good j m).2)
    obtain ⟨i, _ | _, _, _, e, e', ev⟩ := link.down _ _ _ _ _ ev <;> cases e <;> cases e'
    exact notMem_erase j _ (placed _ ev)
  · rintro ⟨c, W⟩ ⟨w, ⟨⟨rid, view, o, v', sh, picks, h⟩, placed⟩, link⟩
    have sh' := shape link sh
    show Sure g ((· ∧ ∃ a, (c a).isSome) <$> goal F .answered ⟨⟨κ.table.pk, committee 0⟩, msg,
      (forged 0 0 (fun z => g (.inl z)) κ.table.pk msg).sig⟩ W) Not
    refine sure_map.2 (sure_map.2 (sure_all _ fun _ ⟨u, a, pick⟩ => ?_))
    have did (i) (n : i ∈ t.signers) : Finished W.log (view, o, v') (0, i) (r κ.table.pk rid) := by
      obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, x, y, z, ev, note⟩, ⟨_, second⟩, _, third⟩ := h i n
      obtain rfl : run = 1 := placed _ s
      obtain ⟨_, _, s, -⟩ := link.up _ _ _ _ _ s
      obtain ⟨_, _, second, u⟩ := link.up _ _ _ _ _ second
      obtain ⟨rfl, rfl⟩ := u nofun
      obtain ⟨_, _, third, u⟩ := link.up _ _ _ _ _ third
      obtain ⟨rfl, rfl⟩ := u nofun
      obtain rfl := link.noted _ _ _ _ _ ev
      obtain ⟨_, _, ev, u⟩ := link.up _ _ _ _ _ ev
      obtain ⟨_, _, rfl⟩ : ∃ k k', y = Output.openers view k k' := by
        cases y <;> simp [Graupel.notes] at note
        exact ⟨_, _, by rw [note]⟩
      obtain ⟨rfl, rfl⟩ := u nofun
      exact ⟨⟨a, picks a pick⟩, 1, _, _, asked κ.table.pk rid ▸ ⟨_, _, s⟩, ⟨_, _, _, ev, List.mem_singleton_self _⟩, second, third⟩
    have inj : Injective fun j : Party => ((0 : L.Place), j) := fun _ _ e => congrArg Prod.snd e
    refine u.2 (view, o, v') _ .first ⟨r κ.table.pk rid, ⟨rfl, rfl⟩, (many.trans_eq (card_image_of_injective _ inj).symm).trans
      (card_le_card fun s n => ?_), fun s n _ => ?_, fun _ c _ ⟨_, i, e, run, s, x, y, z, ev, note⟩ => ⟨?_, nofun⟩⟩
    · obtain ⟨i, m, rfl⟩ := mem_image.1 n
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, (good i m).1⟩, .inl (did i m)⟩
    · obtain ⟨i, m, rfl⟩ := mem_image.1 n
      exact did i m
    · obtain ⟨_, _, s⟩ := s
      obtain ⟨j, _ | _, _, _, rfl, e', ev⟩ := link.down _ _ _ _ _ s
      swap; · cases e'
      obtain ⟨-, rfl⟩ | ⟨m, -⟩ := sh.started _ _ _ ⟨_, _, ev⟩
      · cases e'
      · exact e ▸ mem_image_of_mem _ m
end Graupel.Reshare.Control
