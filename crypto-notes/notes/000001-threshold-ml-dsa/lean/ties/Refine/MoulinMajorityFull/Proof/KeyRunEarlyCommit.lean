import Refine.MoulinMajorityFull.Proof.BatchLocalCommit
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyCommitWide
import Refine.MoulinMajorityFull.Proof.KeyRunEarlyOpen
import Refine.MoulinMajorityFull.Proof.PackedDealForm
open Common Refine.MoulinMajorityFull.Batch MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Classical Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem make_round22 (ρ : ℕ) : (Task.keygen ρ : MoulinMajority.Task G).rounds.getD 22 [] =
    [.echo "locked" (Task.keygen ρ : MoulinMajority.Task G).partyList (Task.keygen ρ : MoulinMajority.Task G).partyList] := by
  simp [Task.rounds, checkRounds]

omit X in
theorem meets_code_eq {T L β : Type} {X₀ : Tables} {line : L → Line} {kind : T → Halt → Prop} {c c' : Result (T × L)}
    {p : Prg β} {l : Line} {R : T → L → β → Prop} (e : c = c') (h : Meets X₀ line kind c' p l R) :
    Meets X₀ line kind c p l R := e ▸ h

theorem commit_wide_meets (hok : G.Ok) {ρ : ℕ} {x : link.Link} {H : Here G} (hx : LinkIs x H .early) (hn : H.l.n = 22)
    (hk : H.l.task = .keygen ρ) (hb : H.bare = false) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hold : H.l.party ∈ H.l.task.parties) (htr : H.l.attempts = 0) (hshort : ShortLine x.line)
    (hbl : link.line.Line.bare x.line = false) (hkeys : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max) :
    Meets X.toTables (·.line) endKind (key.commit_wide x)
      ((earlyP (partyRole X.K) (exchange { echo := (Task.keygen ρ : MoulinMajority.Task G).parties, step := .commit } : PreCommit G _)).run H) x.line
      (fun r x' v => ∃ wide y H' z, r = .Ok wide ∧ v = (.done (y.r, y.lst), tail22State X.toTables y H' z) ∧
        LinkIs x' H' .committed ∧ ShortLine x'.line ∧ link.line.Line.bare x'.line = false ∧ HeadFrame H H' false y ∧
        x'.passed = x.passed ∧ x'.keys = x.keys ∧
        (show alloc.vec.Vec I128 from wide).val.length = 1301 ∧ WideOk (show alloc.vec.Vec I128 from wide).val ∧
        ∀ k, (tail22State X.toTables y H' z).wide k =
          ((movedWideAt (show alloc.vec.Vec I128 from wide).val k : Moulin.Fp),
            (movedWideAt (show alloc.vec.Vec I128 from wide).val k : Fq))) := by
  rw [show (Task.keygen ρ : MoulinMajority.Task G).parties = H.l.task.parties by rw [hk]]
  have hn0 : H.l.n ≠ 0 := by omega
  have hk0 : H.l.task.slots = 0 := by rw [hk]; rfl
  have hnew : H.l.task.receivers = ∅ := by rw [hk]; rfl
  have hF : (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList H.l.task.partyList] := by
    simp only [Here.staged, Link.fields, htr, hn, if_true]
    rw [hk]; exact make_round22 ρ
  have hall := allParties_length_le hok ht
  have hfs : ∀ fs, rounds.empty .Committed = .ok fs → ∃ c, fs.val = [c] ∧
      ∀ kept, FieldIs H.l.task H.l.n kept c (.echo "locked" H.l.task.partyList H.l.task.partyList) := by
    intro fs e
    obtain ⟨r, er, c, hr, hc⟩ := spec_imp_exists (rounds_empty_zero (G := G) wire.Name.Committed)
    rw [e] at er
    obtain rfl : r = fs := by simpa using er.symm
    exact ⟨c, hr, fun kept => hc H.l.task H.l.n kept hk0⟩
  rw [commit_wide_eq]
  show Meets _ _ _ _ ((earlyP (partyRole X.K) (.send ({ echo := H.l.task.parties, step := .commit } : Outgoing G (PartyState G))
    fun r l => .done (r, l))).run H) _ _
  refine meets_send_head_tail (Q := fun d x' y H' => d = () ∧ LinkIs x' H' .committed ∧ ShortLine x'.line ∧
    HeadFrame H H' false y ∧ link.line.Line.bare x'.line = false ∧ x'.passed = x.passed ∧ x'.keys = x.keys) ?_ ?_ ?_
  · refine meets_weaken (meets_line (Link.commit_spec hok hx (by decide) hk0 hb hn0 ht hnp hs hold hshort ?_
      (commit_roundOk hF hold) ?_ ?_) (P := fun l => link.line.Line.bare l = false)
      (fun v l' he => exec_not_bare_of _ he hbl)) (fun _ _ h => h) ?_
    · intro fs dt e hdt
      obtain ⟨c, hc1, hc2⟩ := hfs fs e
      exact commit_round hF hn0 hkeys hc1 hc2 hdt
    · intro fs e
      obtain ⟨c, hc1, hc2⟩ := hfs fs e
      exact commit_formFits hF hc1 (hc2 false) (by simp only [allParties, List.length_append] at hall ⊢; scalar_tac)
        (by simp only [allParties, List.length_append] at hall; scalar_tac)
    · intro fs e
      obtain ⟨c, hc1, hc2⟩ := hfs fs e
      exact commit_tradeFits hF hc1 (hc2 false) hold hnew hn0 hkeys
        (by simp only [allParties, List.length_append] at hall; scalar_tac) hshows
    · rintro t x' v ⟨⟨rfl, hx', hsl, hp', hk', y, hv, hfr⟩, hbl'⟩
      exact ⟨(), y, rfl, hv, rfl, hx', hsl, hfr, hbl', hp', hk'⟩
  · rintro d x2 y H' ⟨rfl, hx2, hsl, hfr, hbl2, hp2, hk2⟩
    refine meets_code_eq (c' := wideCode x2) (by simp [core.result.Result.Insts.CoreOpsTry.branch]) ?_
    have hy : y.n = 22 := hfr.n.trans hn
    have hk' : H'.l.task = .keygen ρ := hfr.t.trans hk
    refine meets_then_pure (meets_line (wide_tail_meets y H' hy hk' x2 hbl2 hsl)
      (P := fun l => link.line.Line.bare l = false) (fun v l' he => exec_not_bare_of _ he hbl2)) ?_
    rintro t L w ⟨⟨wide, z, rfl, hL, rfl, hsh, hlen, hwok, hw⟩, hbL⟩
    refine ⟨_, by simp [partyRole, earlyP], wide, y, H', z, rfl, rfl, ?_, hsh, hbL, hfr, by rw [hL]; exact hp2,
      by rw [hL]; exact hk2, hlen, hwok, fun k => ?_⟩
    · rw [hL]
      obtain ⟨a1, b1, c1, d1, e1, f1, g1, h1, i1, j1, k1, m1⟩ := hx2
      exact ⟨a1, b1, c1, d1, e1, f1, g1, h1, i1, j1, k1, m1⟩
    · rw [hw k]
      ext <;> simp [movedWideAt, Rust.ints, List.getD_eq_getElem?_getD]
      all_goals (rcases ((show alloc.vec.Vec I128 from wide).val)[k]? with _ | a <;> simp)
  · intro e L'
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.MoulinMajorityFull
