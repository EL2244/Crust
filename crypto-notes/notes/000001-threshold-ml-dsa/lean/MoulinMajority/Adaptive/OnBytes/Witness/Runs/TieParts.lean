import MoulinMajority.Adaptive.OnBytes.Witness.Runs.TieBase
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.TieField
/-! # The parts of a round, on both wires -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {σ : Type} {Q : Keep G} {L : ActS G σ} {act : ActA G σ} {I : σ → Prop} {mover : σ → Party G} {kind : σ → ℕ} {Fr : ℕ → Bytes → Prop}
  {armed just : σ → Prop} {l : MoulinMajority.Link (S0 G)} {rid : Option (SessionId G)} {wide : Option ℕ}

theorem forall₂_set {A B : Type} {R : A → B → Prop} {a b} (u : R a b) : ∀ {l l'}, List.Forall₂ R l l' → ∀ c, List.Forall₂ R (l.set c a) (l'.set c b)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ v, 0 => .cons u v
  | _, _, .cons x v, c + 1 => .cons x (forall₂_set u v c)
theorem forall₂_get {A B : Type} {R : A → B → Prop} : ∀ {l l'}, List.Forall₂ R l l' → ∀ (c : ℕ) a, l[c]? = some a → ∃ b, l'[c]? = some b ∧ R a b
  | _, _, .nil, _, _, e => by cases e
  | _, _, .cons x _, 0, _, e => by cases e; exact ⟨_, rfl, x⟩
  | _, _, .cons _ v, c + 1, a, e => forall₂_get v c a e
theorem forall₂_find {A B : Type} {R : A → B → Prop} {p : A → Bool} {q : B → Bool} (e : ∀ a b, R a b → q b = p a) :
    ∀ {l l'}, List.Forall₂ R l l' → Option.Rel R (l.find? p) (l'.find? q)
  | _, _, .nil => .none
  | a :: _, b :: _, .cons x v => by
    rw [List.find?_cons, List.find?_cons, e a b x]
    cases p a
    exacts [forall₂_find e v, .some x]
theorem Rel.set {w w'} (e : Rel Q w w') (c : ℕ) {a b} (u : LinkRel Q a b) : Rel Q { w with links := w.links.set c a } { w' with links := w'.links.set c b } :=
  ⟨e.pk, forall₂_set u e.links c, e.committees, e.barred, e.stored, e.fallen⟩
theorem up_tagged (name i j y) : (upLink l rid wide).tagged name i j y = l.tagged name i j y := by
  simp only [Link.tagged, MoulinMajority.Link.tagged, upLink, up_part]
theorem up_ends (j) : (upLink l rid wide).ends j = l.ends j := by simp only [Link.ends, MoulinMajority.Link.ends, upLink, up_number]
theorem up_peer (x : MoulinMajority.Cut (S0 G)) {s s'} (r : Rel Q s s') (j : Party G) : Option.Rel (LinkRel Q) (x.peerLink s j) ((upCut x).peerLink s' j) :=
  forall₂_find (fun a b e => by rw [e.1, up_bytes]; rfl) r.links
theorem up_common' (ht : l.task.slots = 0) (x : MoulinMajority.Cut (S0 G)) {s s'} (r : Rel Q s s') (a : Stream) (c : Bytes) :
    (upLink l rid wide).common (upCut x) s' a c = upB (l.common x s a c) := by
  have ta : (upLink l rid wide).task = upT l.task := rfl
  unfold Link.common MoulinMajority.Link.common upB MoulinMajority.Broadcast.up
  rw [ta]
  dsimp only
  rw [up_audits, up_candidates]
  congr 1
  · rw [up_find x _ _ fun f => ?_]
    cases f <;> rfl
  · rw [up_find x _ _ fun f => ?_]
    cases f <;> rfl
  · funext j
    erw [up_listed]
    cases x.listed j with
    | none => rfl
    | some y => exact congrArg (unpack · y.2) (up_entry' y.1 j ht)
  · funext j
    erw [up_bytes]
    by_cases n : l.n = 1
    · erw [if_pos n, if_pos ⟨n, notMem_empty _⟩]
      have := up_peer x r j
      generalize x.peerLink s j = p at this
      generalize (upCut x).peerLink s' j = p' at this
      cases this with
      | none => rfl
      | some e => rw [e.1]; rfl
    · erw [if_neg n, if_neg fun c : l.n = 1 ∧ _ => n c.1]
theorem up_received (ht : l.task.slots = 0) (x : MoulinMajority.Cut (S0 G)) : (upLink l rid wide).received (upCut x) = l.received x := by
  have ta : (upLink l rid wide).task = upT l.task := rfl
  funext b j
  unfold Link.received MoulinMajority.Link.received
  rw [ta, if_neg (c := (upT l.task).slots ≠ 0) (fun c => c ((up_slots _).trans ht)), if_neg (c := l.task.slots ≠ 0) (fun c => c ht)]
  by_cases q : j = l.party
  · erw [if_pos q, if_pos q]; rfl
  erw [if_neg q, if_neg q]
  simp only [upCut]
  erw [List.find?_map]
  have (p p' : (MoulinMajority.Field (S0 G) × Party G) × Bytes → Bool) (e : p = p') :
      ((x.ps.find? p).map fun y => ((upField y.1.1, y.1.2), y.2)).elim 0 (fun y => unpack (y.1.1.piece (upT l.task)).1 y.2) =
        (x.ps.find? p').elim 0 fun y => unpack (y.1.1.piece l.task).1 y.2 := by
    subst e
    cases x.ps.find? p with
    | none => rfl
    | some y => exact congrArg (fun f => unpack f.1 y.2) (up_piece y.1.1 ht)
  refine this _ _ (funext fun ⟨⟨f, i⟩, y⟩ => decide_eq_decide.2 (and_congr Iff.rfl (or_congr ?_ (up_inj_deal f b))))
  cases f <;> rfl
/-- The audit of seeds carries over and keeps I. -/
def Audits (L : ActS G σ) (act : ActA G σ) (I : σ → Prop) (l : MoulinMajority.Link (S0 G)) : Prop :=
  2 ≤ l.n → ∀ b s y s' rid wide, I s → L (.audit l b) s y s' → act (.audit (upLink l rid wide) (upM b)) s y s' ∧ I s'
theorem Tied.audits (T : Tied L act mover kind Fr) (l : MoulinMajority.Link (S0 G)) : Audits L act (fun _ => True) l :=
  fun _ b s y s' rid wide _ c => ⟨T.audit l b s y s' rid wide c, trivial⟩
theorem audits_early (h : l.n < 2) : Audits L act I l := fun c => absurd h (by omega)
variable (T : Secs L act mover kind Fr armed just) (st : Steady mover kind armed I)
include T st
theorem al_entry (ht : l.task.slots = 0) (au : Audits L act I l) (b : MoulinMajority.Message (S0 G)) (f : MoulinMajority.Field (S0 G)) (k : Plainish f) :
    Al Q L act I I Eq (l.entry b f) ((upLink l rid wide).entry (upM b) (upField f)) := by
  cases f with
  | packed _ => exact k.elim
  | ciphertexts a c => exact .pure (congrArg (List.flatMap _) (up_targets (.ciphertexts a c) l.party ht).symm)
  | deal d => exact .pure (congrArg₂ (fun F (S : List (Party G)) => S.flatMap fun j => pack F (b.deal d j)) (up_dealForm ht d).symm (up_targets (.deal d) l.party ht).symm)
  | octets s =>
    unfold MoulinMajority.Link.entry Link.entry
    dsimp only [upField]
    show Al Q L act I I Eq (match l.n with | 0 => _ | 1 => _ | _ => _) (match l.n with | 0 => _ | 1 => _ | _ => _)
    rcases e : l.n with _ | _ | n
    · refine (Al.mapM_same _ fun ⟨x, c⟩ _ => ?_).map fun _ _ r => r ▸ rfl
      show Al Q L act I I Eq _ (down (.sec (.commitHash x false [l.nonce, le 2 ((upT l.task).number l.party), le 2 c])))
      rw [up_number]; exact al_commit T st _ _ _
    · show Al Q L act I I Eq _ (List.flatten <$> ((upT l.task).partners l.party).mapM fun j =>
        down (.sec (.commitHash (l.runs j) true (l.sid :: ((upLink l rid wide).ends j).map (le 2 ∘ (upT l.task).number)))))
      rw [up_partners, show (upT l.task).number = l.task.number from funext (up_number _)]
      refine (Al.mapM_same _ fun j _ => ?_).map fun _ _ r => r ▸ rfl
      rw [up_ends]; exact al_commit T st _ _ _
    · exact Al.down (x := .audit l b) (x' := .audit (upLink l rid wide) (upM b)) fun s y s' i c =>
        let u := au (by omega) b s y s' rid wide i c; ⟨y, u.1, rfl, u.2⟩
  | nonces => exact .pure rfl
  | sum _ _ => exact .pure rfl
  | toCoordinator _ _ => exact .pure rfl
  | batched _ _ => exact .pure rfl
  | list f => exact .pure rfl
  | word _ => exact .pure rfl
  | image _ => exact .pure rfl
  | clear _ => exact .pure rfl
  | echo n a c f m => exact .pure (congrArg (pack · (b.entry l.party)) (up_entry' (.echo n a c f m) l.party ht).symm)
theorem al_message (e : LinkRel Q l (upLink l rid wide)) (au : Audits L act I l) (b : MoulinMajority.Message (S0 G)) :
    Al Q L act I I Eq (l.message b) ((upLink l rid wide).message (upM b)) := by
  unfold MoulinMajority.Link.message Link.message
  have ht := e.2.1
  refine Al.map (Al.mapM_eq' upField ?_ fun f m => (al_entry T st ht au b f (e.fields.2 f (List.mem_of_mem_filter m))).bind fun x x' r => ?_) fun _ _ r => r ▸ rfl
  · rw [e.fields.1, List.filter_map, e.task]
    exact congrArg _ (List.filter_congr fun f _ => decide_eq_decide.2 (by rw [up_senders]; rfl))
  subst r
  rw [e.task, e.party]
  dsimp only
  rw [up_targets f l.party ht]
  cases f with
  | echo name a b' f m => exact (Al.mapM_same _ fun j _ => al_tag T st _ (up_tagged ..).symm).map fun _ _ r => r ▸ rfl
  | batched name x =>
    exact (Al.mapM_same _ fun j _ => al_tag T st _ ((up_tagged ..).trans
      (congrArg (fun F => l.tagged name l.party j (pack F.1 (b.entry j))) (up_piece (.batched name x) ht))).symm).map fun _ _ r => r ▸ rfl
  | _ => exact .pure rfl
theorem al_put (e : LinkRel Q l (upLink l rid wide)) (au : Audits L act I l) (c : ℕ) (y : MoulinMajority.Response (S0 G)) :
    Al Q L act I I Eq (l.put c y) ((upLink l rid wide).put c (upR y)) := by
  have shut : ∀ w w', Rel Q w w' → Rel Q { w with links := w.links.set c { l with isOpen := false } }
      { w' with links := w'.links.set c { upLink l rid wide with isOpen := false } } := fun w w' r => r.set c ⟨rfl, e.2⟩
  cases y with
  | sent b =>
    refine Al.bind (Al.modify fun w w' r => ?_) fun _ _ _ => al_message T st e au b
    refine r.set c ⟨?_, e.2⟩
    refine congrArg (fun x : Bool => ({ upLink l rid wide with last := upM b, isOpen := !x } : Link G)) ?_
    rw [e.fields.1, List.any_map, e.task, up_slots]
    congr 1; funext f; cases f <;> rfl
  | complaint j => exact (Al.modify shut).bind fun _ _ _ => .pure (congrArg (le 1) (up_number l.task j).symm)
  | quiet => exact (Al.modify shut).bind fun _ _ _ => .pure rfl
  | disclosed k d => exact (Al.modify shut).bind fun _ _ _ => .pure rfl
theorem al_spoiled (x : MoulinMajority.Cut (S0 G)) : Al Q L act I I Eq (l.spoiled x) ((upLink l rid wide).spoiled (upCut x)) := by
  unfold MoulinMajority.Link.spoiled Link.spoiled
  refine (Al.filterM (fun y : (MoulinMajority.Field (S0 G) × Party G) × Bytes => ((upField y.1.1, y.1.2), y.2)) x.ps fun ⟨⟨f, j⟩, y⟩ _ => ?_).map fun a a' r => ?_
  · cases f with
    | echo name a b' f m => exact (al_check T st _ ((up_tagged ..).symm.trans (congrArg _ (up_bytes x j).symm)) _).map fun _ _ r => r ▸ rfl
    | batched name x => exact (al_check T st _ (up_tagged ..).symm _).map fun _ _ r => r ▸ rfl
    | _ => exact .pure rfl
  · subst r; exact congrArg List.toFinset (by erw [List.map_map]; rfl)
theorem al_keyed (K : Kem) (m pairs r') (x : MoulinMajority.Cut (S0 G)) {s s'} (r : Rel Q s s')
    (same : l.task.receivers ≠ ∅ → ∀ z ∈ x.ps, ∃ b' ∈ x.peerLink s z.1.2, b'.parts = l.parts ∧ (b'.sent l.party).1 = z.2) :
    Al Q L act I I (fun a a' => a' = upLink a rid wide ∧ ∃ keys runs apart, a = { l with keys := keys, runs := runs, apart := apart })
      (l.keyed ⟨K, id, m⟩ x s) ((upLink l rid wide).keyed ⟨K, id, pairs, r'⟩ (upCut x) s') := by
  have ch (j : Party G) (ct : Bytes) : (∃ b ∈ (upCut x).peerLink s' j, b.parts = l.parts ∧ (b.sent l.party).1 = ct) ↔
      ∃ b ∈ x.peerLink s j, b.parts = l.parts ∧ (b.sent l.party).1 = ct := by
    have := up_peer x r j
    generalize x.peerLink s j = p at this
    generalize (upCut x).peerLink s' j = p' at this
    cases this with
    | none => simp
    | some e => rw [e.1]; simp [upLink]
  have chg : (((upCut x).ps.filter fun ((_, j), ct) => ¬ ∃ b ∈ (upCut x).peerLink s' j, b.parts = l.parts ∧ (b.sent l.party).1 = ct).map (·.1.2)) =
      (x.ps.filter fun ((_, j), ct) => ¬ ∃ b ∈ x.peerLink s j, b.parts = l.parts ∧ (b.sent l.party).1 = ct).map (·.1.2) := by
    conv_lhs => arg 2; arg 2; unfold upCut
    dsimp only
    rw [List.filter_map, List.map_map]
    exact congrArg₂ List.map rfl (List.filter_congr fun ⟨⟨f, j⟩, ct⟩ _ => decide_eq_decide.2 (not_congr (ch j ct)))
  have pa : (upT l.task).part = l.task.part := funext (up_part _)
  have nu : (upT l.task).number = l.task.number := funext (up_number _)
  have en : (upLink l rid wide).ends = l.ends := funext up_ends
  unfold MoulinMajority.Link.keyed Link.keyed
  rw [en]
  show Al Q L act I I _ _ (let t := upT l.task; let i := l.party; _)
  dsimp only
  rw [show (upLink l rid wide).task = upT l.task from rfl, pa, nu, up_receivers, up_partners]
  refine Al.join (R := Eq) Iff.rfl (fun _ => .pure rfl) (fun _ => al_hash T st _ rfl) fun y y' e => ?_
  subst e
  refine Al.skip ?_ ?_
  · refine (Classical.em (l.task.receivers = ∅)).imp_right fun n j mj => ?_
    erw [chg] at mj
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 mj
    obtain ⟨m₁, m₂⟩ := List.mem_filter.1 mz
    exact absurd (same n z m₁) (by simpa using m₂)
  refine (Al.mapM_eq (fun y : (MoulinMajority.Field (S0 G) × Party G) × Bytes => ((upField y.1.1, y.1.2), y.2)) x.ps fun ⟨⟨f, j⟩, ct⟩ _ =>
    (Al.need id).bind fun _ _ _ => (al_pair T st _ _ _ _ _).map fun _ _ r => r ▸ rfl).bind fun got got' e => ?_
  subst e
  refine (Al.mapM_same _ fun j _ => (al_run T st _ _).map fun _ _ r => r ▸ rfl).bind fun runs runs' e => .pure ⟨?_, _, _, _, rfl⟩
  subst e
  erw [chg]
  simp only [upLink, r.fallen]
  congr 1
  exact Eq.trans (congrArg₂ (· ++ ·) rfl (List.filter_eq_nil_iff.2 fun _ _ => by simp)) (List.append_nil _)
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
