import Refine.MoulinMajorityFull.Proof.BatchStaged
import Refine.MoulinMajorityFull.Proof.LinkFormed
import Refine.MoulinMajorityFull.Proof.PrepBase
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem linkRoundK_of {s : Stage} {x : link.Link} {H : Here G} (hx : LinkIs x H s) (hfit : LinkFits H.l.task)
    (hsh : H.l.task.attempts ≠ 0 → H.bare = false → s = .shows)
    (hlen : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hruns : s = .shows → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hsm : 32 * (allParties H.l.task).length ≤ Usize.max)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {step : Step} (hF : Round X.toTables fs dt H b echo lists spread step)
    (hreply : HasReply (H.staged step)) (htag : ((H.staged step).l.fields.filter Tagged).length ≤ 1)
    (hlisted : ((H.staged step).l.fields.filter fun f => Listed f && decide (H.l.party ∈ f.senders H.l.task)).length ≤ 1)
    (hechoes : ∀ f ∈ (H.staged step).l.fields, Tagged f → ∀ j ∈ f.senders H.l.task, j ≠ H.l.party → j ∈ echo)
    (hlp : ListsPass X.toTables H b echo lists spread step) (hlock : step ≠ .commit)
    (hvecs : ∀ c ∈ fs.val, (allParties H.l.task).length * (c.entry.val.length + c.other_entry.val.length + 33) ≤ Usize.max)
    (hoct : ∀ f ∈ (H.staged step).l.fields, (∀ s, f ≠ .octets s) ∨ H.l.task.receivers = ∅)
    (htotal : 8 * ((H.staged step).l.fields.map fun f => if H.l.party ∈ f.senders H.l.task then
      entrySize (H.staged step).l H.l.party f + 32 * tagCount H.l.task H.l.party f else 0).sum ≤ Usize.max)
    (hfrom : ∃ c ∈ fs.val, c.from ≠ .Coordinator) (hnewR : (∃ c ∈ fs.val, c.from = .New) → ∀ c ∈ fs.val, c.from ≠ .Rounders)
    (hpieces : ∀ bare : Bool, Loops.piecesCount ((H.staged step).l.fields.flatMap (·.common H.l.task)) ≤ Usize.max ∧
      Loops.piecesCount (formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare (H.staged step).l.fields)) ≤ Usize.max)
    (hforms : ∀ bare : Bool, 8 * sizeOf' (formsOf (·.common H.l.task) (H.staged step).l.fields) + 64 ≤ Usize.max ∧
      8 * sizeOf' (formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare (H.staged step).l.fields)) + 64 ≤ Usize.max)
    (hfirst : ∀ (i : ℕ) (f : MoulinMajority.Field G), (H.staged step).l.fields[i]? = some f → Tagged f = true →
      ∀ i' < i, ∀ f' : MoulinMajority.Field G, (H.staged step).l.fields[i']? = some f' → Listed f' = false)
    (hsorted : H.l.task.attempts ≠ 0 → ∀ f ∈ (H.staged step).l.fields, Tagged f = true → (f.sources H.l.task H.l.party).Pairwise (· < ·))
    (hkeys : H.bare = false → ∀ f ∈ (H.staged step).l.fields, Tagged f = true → ∀ j ∈ f.sources H.l.task H.l.party,
      (H.keys j).length = 64)
    (htagN : ∀ f ∈ (H.staged step).l.fields, Tagged f = true → H.l.n ≠ 0) :
    LinkRoundK s fs dt H b echo lists spread step := by
  refine ⟨⟨hF, ⟨hreply, htag, hlisted, hechoes, hlp, ?_⟩, ⟨hsm, hvecs, hoct, htotal⟩, hfit.task, hfit.points, hfit.small⟩,
    ⟨hfrom, hnewR, hpieces, hforms, hlen, hruns, hfirst, hsorted, hkeys, htagN⟩⟩
  constructor
  · rintro ⟨rfl, hb⟩
    obtain ⟨a, b', c⟩ := hx.showing rfl
    refine ⟨a, b', c, ?_, hb⟩
    cases step <;> simp_all
  · rintro ⟨a, -, -, -, hb⟩
    exact ⟨hsh a hb, hb⟩

omit X in
theorem showUsizeBig : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem show_round (hG : G.Ok) {s : Stage} {x : link.Link} {H : Here G} (hx : LinkIs x H s)
    (hfit : LinkFits H.l.task) (htr : H.l.attempts = 0) (hsh : H.l.task.attempts ≠ 0 → H.bare = false → s = .shows)
    (hlen : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hruns : s = .shows → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    {k : ℕ} (hk : k < 2 ^ 21) (hfl : H.l.task.rounds.getD H.l.n [] = [.sum H.l.task.dealers [(false, k)]])
    {e : alloc.vec.Vec U8} {fs' : alloc.vec.Vec wire.Field} {dt' : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G}
    (hbf : BesideFields k (alloc.vec.Vec.new wire.Field) fs') (hd : dt'.val = [e])
    (he : bytes e.val = if H.l.party ∈ H.l.task.dealers then MoulinMajority.pack [(false, k)] b.sum else []) :
    LinkRoundK s fs' dt' H b ∅ false false .other := by
  wlog hf0 : H.staged .other = H generalizing H with W
  · refine linkRoundK_staged ?_
    apply W <;> first | exact staged_idem _ _ | exact LinkIs.staged (by assumption) _ | assumption | (rw [staged_idem]; assumption)
  have big := showUsizeBig
  obtain ⟨n, hn', f, ef, efs⟩ := hbf
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
  obtain rfl : f' = f := by simpa [e'] using ef
  have hfs : fs'.val = [f'] := by simpa [alloc.vec.Vec.new] using efs
  have hF : H.l.fields = [.sum H.l.task.dealers [(false, k)]] := by rw [Link.fields, if_pos htr]; exact hfl
  have hfis : ∀ kept, FieldIs H.l.task H.l.n kept f' (.sum H.l.task.dealers [(false, k)]) := fun kept => hn' ▸ shown_fieldIs sp _ _
  have hone : ∀ {i : ℕ} {g : MoulinMajority.Field G}, [Field.sum H.l.task.dealers [(false, k)]][i]? = some g →
      i = 0 ∧ g = .sum H.l.task.dealers [(false, k)] := by
    intro i g h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hall := allParties_length_le hG hfit.task
  have hlen' : dt'.val.length = fs'.val.length := by rw [hd, hfs]; rfl
  have hsent : ∀ i (hi : i < fs'.val.length) g, (H.staged .other).l.fields[i]? = some g → H.l.party ∈ g.senders H.l.task →
      Yields X.toTables ((H.staged .other).entry b g) (bytes (dt'.val[i]'(hlen' ▸ hi)).val) := by
    intro i hi g hg hs
    rw [hf0, hF] at hg
    obtain ⟨rfl, rfl⟩ := hone hg
    have hdl : H.l.party ∈ H.l.task.dealers := by simpa [Field.senders] using hs
    rw [hf0]
    simp only [hd, List.getElem_cons_zero, he, if_pos hdl, Here.entry]
    exact gives_pure (X := X.toTables) _
  have hfacts : EntryFacts H .other := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  have hFl : Round X.toTables fs' dt' H b ∅ false false .other :=
    round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hfis false) .nil⟩ hlen' hsent hfacts
      (fun i g hg _ ht _ => by rw [hf0, hF] at hg; obtain ⟨rfl, rfl⟩ := hone hg; simp [tagCount] at ht)
      (fun _ i _ _ _ hg => by rw [hf0, hF] at hg; obtain ⟨-, h⟩ := hone hg; cases h)
      (fun i _ g hg hm => by rw [hf0, hF] at hg; obtain ⟨-, rfl⟩ := hone hg; cases hm)
  have hw : width false ≤ 64 := by unfold width; split <;> omega
  have hsz : Form.size [(false, k)] ≤ 8 * k := by
    simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have := Nat.mul_le_mul_left k hw; omega
  obtain ⟨-, -, -, hve, hoe, hfr, -⟩ := sp
  have hel : f'.entry.val.length = 1 := hve.length_eq
  refine linkRoundK_of hx hfit hsh hlen hruns (by omega) hFl ?_ ?_ ?_ ?_ ?_ (fun h => by cases h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    try simp only [hf0, hF]
  · simp [HasReply, hF]
  · simp [Tagged]
  · simp [Listed]
  · intro g hg ht; simp at hg; subst hg; simp [Tagged] at ht
  · simp [ListsPass, sentRun]
  · intro c hc; rw [hfs] at hc; simp at hc; subst hc; rw [hoe, hel]; omega
  · intro g hg; simp at hg; subst hg; exact .inl fun _ h => by cases h
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs
    · rename_i hdl
      have hdl' : H.l.party ∈ H.l.task.dealers := by simpa [Field.senders] using hdl
      simp [entrySize, tagCount, ByteBlame.sentForm, Field.senders, hdl', sizeOf']
      omega
    · omega
  · exact ⟨f', by rw [hfs]; simp, by rw [hfr]; exact fun h => by cases h⟩
  · rintro ⟨c, hc, hcn⟩; rw [hfs] at hc; simp at hc; subst hc; rw [hfr] at hcn; cases hcn
  · intro bare
    simp [Loops.piecesCount, Field.common, formsOf, privateForms, replyFieldsOf, Field.sources, Field.targets]
    omega
  · intro bare
    simp [sizeOf', Field.common, formsOf, privateForms, replyFieldsOf, Field.sources, Field.targets]
    omega
  · intro i g hg ht; obtain ⟨-, rfl⟩ := hone hg; simp [Tagged] at ht
  · intro _ g hg ht; simp at hg; subst hg; simp [Tagged] at ht
  · intro _ g hg ht; simp at hg; subst hg; simp [Tagged] at ht
  · intro g hg ht; simp at hg; subst hg; simp [Tagged] at ht
end Refine.MoulinMajorityFull
