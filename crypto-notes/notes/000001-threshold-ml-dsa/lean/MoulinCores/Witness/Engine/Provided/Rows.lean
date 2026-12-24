import MoulinCores.Witness.Engine.Provided.Pulled
import MoulinCores.Witness.Engine.Supply.Layer
import MoulinCores.Main

/-! # One provision meets all premises on the rows 17 of 25 and 13 of 25 -/
noncomputable section
namespace MoulinCores.Run.Pulled
open Common Finset Function Classical SeedEngine SeedEngine.Witness Run.Frame Bytewise MoulinCores.Witness Run.Witness
attribute [-instance] Slots.primeQ
variable {p : Profile}

/-- For each way to read replies there is one deployment, and one reading of streams in the form with Keccak, in which a seed gives its values by spare strings. With each way
to take strings, each hash of the set-up, each keyed function and up to `2^64` runs they give a provision that is ready for `2^127` calls of `H'` and `2^113` moves. Layer keys
have 32 bytes, and some reading of pieces meets the premises on the keys after the message with each function for pads and all digests. -/
def Provisioned (F : Frame p) : Prop := ∃ h : Narrow F, ∀ read, ∃ (D : F.Deployment) (C₀ : Sets p.Party p.f) (R : Readers F ∅ C₀) (P : (F.setting ∅ C₀).Program)
  (pieces : Long 1 → F.rings.Secrets), D.read = read ∧ BySpares R.seed R.refused ∧ ∀ I split fill n H F₀, n ≤ 2 ^ 64 →
    let K := supply h R I n H F₀
    Ready D (provision K P split fill) (2 ^ 127) (2 ^ 113) ∧
      (∀ pad digest name, (second P split fill (later h R I n H F₀ pieces pad digest name)).Ok (1 / 2 ^ 261)) ∧
      ∀ pad digest, (first P split fill ⟨layer h R I n H F₀, pad, digest⟩).toLayer.Ok
theorem provisioned {F : Frame p} (h : Narrow F) (tail : Coin ≃ F.Tail) (mac : Bytewise.Word ≃ F.Mac) (c : p.Crew)
    (deploy : ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (Common.q ^ 11))
    (sized : ∀ C C', (F.setting C C').Sized 260 ∧ ∀ b, residues ((F.setting C C').more b).Λ = 2 ^ 260) (blocks : p.slots ≤ 2 ^ 10)
    (many : 2 * p.f + 1 ≤ p.N) : Provisioned F := by
  refine ⟨h, fun read => ?_⟩
  obtain ⟨plan, ok⟩ := deploy read
  obtain ⟨D, e, dk, all⟩ := Bytewise.met h tail mac _ ok sized blocks many
  let C₀ : Sets p.Party p.f := ⟨_, (Deploy.widen_spec (C := ∅) ok.sizes.2 (Nat.zero_le _)).2⟩
  let o : F.Order := ⟨.kits, c, 0, 0, fun a => (Classical.arbitrary _, a), fun _ _ => none, fun _ => Classical.arbitrary _, none, []⟩
  obtain ⟨-, R, spare, one⟩ := all ∅ C₀ (empty_subset _)
  obtain ⟨⟨_, pieces, -, keys⟩, -⟩ := later_met h R
  refine ⟨D, C₀, R, o.program' ((D.plan o).at ∅ C₀), pieces, e, spare, fun I split fill n H F₀ hn => ⟨?_, fun pad digest name => ?_, fun pad digest => ?_⟩⟩
  · refine ready split fill Main.errorsAtSize h dk le_rfl (one I n H F₀ hn) rfl (fun C C' within => ?_) (Nat.zero_le _)
    obtain ⟨-, _, -, m⟩ := all C C' within
    exact ⟨_, m ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩ 0 (0, 0, 0) (fun _ _ => Classical.arbitrary _) (Nat.zero_le _)⟩
  · exact ⟨(keys I n H F₀ pad digest name).cut, (keys I n H F₀ pad digest name).pieces⟩
  · exact (layer_even h R I n H F₀ ⟨layer h R I n H F₀, pad, digest⟩ rfl).2

/-- **The second kind.** On the row 17 of 25 beside 8, at the widths of its chains and with batches of up to 128, one deployment and one provision meet the premises of
`ProvidedSecond` and `ProvidedKeys` but for the counts of an adversary, and the price of the engine is at most `2^-121` for `2^62` requests. The frame has one slot, no packed place and checks in degree 260. All
programs read streams alike, and the KEM is a toy. Hashes and keyed functions are any, so the terms of solvers may be large. On keys the `2^113` moves include the reads
of keys, which leaves under `2^93` calls of Release. The price is one term of the bound. Beside it stand `kemRest` or `dealRest`, with no figure, and the floor of
`2^-101` at `2^65` tests. -/
theorem second_provided : chains.Serve chained ⟨2 ^ 67, 2 ^ 65⟩ ∧ Bytewise.second.most = 128 ∧ Bytewise.second.rings.Ok (bits 252) ∧ Provisioned Bytewise.second := by
  obtain ⟨serve, most, rings, -⟩ := second_supplied
  have h := narrow_second 13 (2 ^ 13) (by norm_num) (by norm_num)
  have := h.plain.1
  obtain ⟨C', hC⟩ : ∃ C' : Finset chained.Party, #C' = chained.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := wider_setting 13 (2 ^ 13) (C := ∅) (C' := ⟨C', hC⟩) (empty_subset _)
  obtain ⟨c, -, hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)
  exact ⟨serve, most, rings, provisioned h (.refl _) macBits ⟨c, hc⟩ (fun read => deployed Witness.met.2 (refit_ok (listed 16) (listed 40) (wider_ok _ _))
    (roomy_refit _ _ (roomy_second _ _ (by norm_num) (by norm_num))) ⟨s.one, (by norm_num : 8 ≤ 25)⟩ ⟨s.field, s.char, s.order, s.free ()⟩
    (sized_second 13 (2 ^ 13) ∅ ⟨C', hC⟩) (@residues_galoisField Common.q 11 (_) ⟨by norm_num⟩) read) (sized_second _ _) (by norm_num : 34 ≤ 2 ^ 10) (by norm_num : 2 * 8 + 1 ≤ 25)⟩
/-- **The first kind.** The same holds for `First.Provided` and `First.ProvidedKeys` on the row 13 of 25 beside 12, with tags and all 25 holders as the panel. -/
theorem first_provided : Tagged.chains.Serve (Tagged.row Tagged.chains.dev) ⟨2 ^ 67, 2 ^ 65⟩ ∧ Bytewise.first.most = 128 ∧ Bytewise.first.tagged ∧
    (∀ c, (univ : Finset _) ⊆ Bytewise.first.preparers c) ∧ Wire.First.Ok Bytewise.first.rings (fun _ => univ) (bits 252) ∧ Provisioned Bytewise.first := by
  obtain ⟨serve, most, tags, panel, rings, -⟩ := first_supplied
  have h := narrow_first 13 9000 (by norm_num) (by norm_num)
  have := h.plain.1
  obtain ⟨C', hC⟩ : ∃ C' : Finset (Tagged.row Tagged.chains.dev).Party, #C' = (Tagged.row Tagged.chains.dev).f :=
    ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := Tagged.setting_ok Tagged.chains.dev 13 9000 (C := ∅) (C' := ⟨C', hC⟩) (empty_subset _)
  obtain ⟨c, -, hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 13) (by simp)
  exact ⟨serve, most, tags, panel, rings, provisioned h (.refl _) macBits ⟨c, hc⟩ (fun read => deployed Tagged.met.2 (refit_ok (listed 16) (listed 40) (Tagged.frame_ok _ _ _))
    (roomy_refit _ _ (Tagged.roomy _)) ⟨s.one, (by norm_num : 12 ≤ 25)⟩ ⟨s.field, s.char, s.order, s.free ()⟩
    (sized_first 13 9000 ∅ ⟨C', hC⟩) (@residues_galoisField Common.q 11 (_) ⟨by norm_num⟩) read) (sized_first _ _) (by norm_num : 2 ≤ 2 ^ 10) (by norm_num : 2 * 12 + 1 ≤ 25)⟩

/-- The reply `m`, with the own lists of `j` taken from `sent`. -/
def withOwn {F : Frame p} (k : F.Sketch) (j : p.Party) (sent m : F.Reply) : F.Reply :=
  { m with
    prog x := if k.owner x = some j then sent.prog x else m.prog x
    nbit := update m.nbit j (sent.nbit j), note := update m.note j (sent.note j), kbit := update m.kbit j (sent.kbit j), part := update m.part j (sent.part j) }
/-- **Honest strings exist, and they need not hold own lists.** Let numbers name the strings. Then some ways to read replies and to take strings give, for each reply and each
list of private replies, a string from which a party takes this list and reads this reply, with its own lists from its memory. Under each pair of sets these lists
stand in each completed string. No run uses these strings, and the claim does not say that all parties complete to one string. -/
theorem strings_met (F : Frame p) (e : F.Str ≃ ℕ) : ∃ (read : F.Outline → ℕ → F.Str → Option F.Reply)
    (split : F.Sketch → p.Party → ℕ → F.Str → List ((x : F.Spot) × (F.kind x.sort).V)) (fill : F.Sketch → p.Party → ℕ → F.Reply → F.Str → F.Str),
    (∀ m l, ∃ s, ∀ k j r sent, split k j r s = l ∧ read k.toOutline r (fill k j r sent s) = some (withOwn k j sent m)) ∧
    ∀ plan C C' (V : F.Provision) O, V.fill = fill → Setting.Fill.Puts (Deployment.rules C C' ⟨plan, read⟩).profile (V.supply C C' O).intake.fill := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → F.Reply × List ((x : F.Spot) × (F.kind x.sort).V), Surjective g := exists_surjective_nat _
  refine ⟨fun _ _ s => some (g (e s)).1, fun _ _ _ s => (g (e s)).2, fun k j _ sent s => e.symm (surjInv hg (withOwn k j sent (g (e s)).1, [])),
    fun m l => ⟨e.symm (surjInv hg (m, l)), fun _ _ _ _ => by simp only [e.apply_symm_apply, surjInv_eq, and_self]⟩, fun plan C C' V O hV P j r sent s m hm x hx own => ?_⟩
  change Option.map _ (some (g (e (V.fill _ _ _ _ _))).1) = _ at hm
  simp only [hV, e.apply_symm_apply, surjInv_eq, Option.map_some, Option.some.injEq] at hm
  subst hm
  have whole : ¬ x.IsBundle := by rintro ⟨_, rfl⟩; cases own
  have open' (y) (b : x = .prog y) : P.target y = none := by
    subst b
    simp only [Setting.Program.owner] at own
    unfold Setting.Program.target
    split at own <;> first | (rename_i h; rw [h]; done) | cases own
  refine (if_pos ⟨hx, r.succ_ne_zero, whole, open'⟩).trans ?_
  cases x
  case prog => exact if_pos own
  all_goals cases own
  all_goals simp only [Reply.at, withOwn, update_self, Reply.of]

end MoulinCores.Run.Pulled
