import Refine.Seed.Proof.SessionTop.RareCells
import Refine.Seed.Proof.SessionTop.Ext

/-! # An honest post reads back in the game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Joins Dealing File dom runOf countedCtx echoCtx)
open _root_.Seed.Session.Real (In Secrets joinList)

variable {Pr : Type} {st : setup.Setup} {G : Given Pr}
variable {vk : Pr ⊕ Party → Vk} {z : Z st G} {T : Posts}
variable [Fintype Pr] {x : Secrets (frame st G)}

open Refine.Seed.Session.Proof.Params

namespace Back
/-! ## Bytes -/
theorem ofBlock_length {n : ℕ} (b : Block n) : (ofBlock b).length = n := List.length_ofFn
theorem ofBlock_lt {n : ℕ} (b : Block n) : ∀ v ∈ ofBlock b, v < 256 := fun v hv => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact (b i).isLt
theorem toBlock_ofBlock {n : ℕ} (b : Block n) : toBlock n (ofBlock b) = b := funext fun i => Fin.ext (by
  show (ofBlock b).getD i.val 0 % 256 = _
  rw [ofBlock, getD_nat (ofFn_at' _ i), Nat.mod_eq_of_lt (b i).isLt])
theorem ofBlock_toBlock {n : ℕ} {l : List ℕ} (h : l.length = n) (hb : ∀ v ∈ l, v < 256) : ofBlock (toBlock n l) = l := by
  apply List.ext_getElem (by rw [ofBlock_length, h])
  intro i _ hi
  simp only [ofBlock, toBlock, List.getElem_ofFn]
  show l.getD i 0 % 256 = _
  rw [List.getD_eq_getElem _ _ hi, Nat.mod_eq_of_lt (hb _ (List.getElem_mem hi))]
theorem ctBytes_some (b : Block 1568) : ctBytes (some b) = ofBlock b := by
  rw [ctBytes, Option.map_some, Option.getD_some]
theorem ctOf_ofBlock (b : Block 1568) : ctOf (ofBlock b) = some b := by
  rw [ctOf, if_pos (ofBlock_length b), toBlock_ofBlock]
theorem ctOf_ctBytes (c : Ct) : ctOf (ctBytes c) = c := by
  cases c
  · rfl
  · rw [ctBytes_some, ctOf_ofBlock]
theorem ctBytes_lt (c : Ct) : ∀ v ∈ ctBytes c, v < 256 := by
  cases c
  · exact nofun
  · rw [ctBytes_some]; exact ofBlock_lt _
theorem pack12_lt : ∀ l : List ℕ, ∀ v ∈ pack12 l, v < 256
  | [] => nofun
  | [a] => by simp only [pack12, List.mem_cons, List.not_mem_nil, or_false]; omega
  | a :: b :: l => by
    simp only [pack12, List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, pack12_lt l⟩
theorem packF_lt (l : List F) : ∀ v ∈ packF l, v < 256 := pack12_lt _
theorem bytesOf_lt (d : Dig) : ∀ v ∈ Log.bytesOf d, v < 256 := fun v hv => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact (d i).isLt
theorem opt_lt {α : Type} (f : α → List F) : ∀ o : Option α, ∀ v ∈ (o.map fun y => packF (f y)).getD [], v < 256
  | none => nofun
  | some _ => packF_lt _

theorem like (T : Posts) : Like G.base (testing G T) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun n => ?_⟩
  have : (fit n []).length = n := by simp [fit]
  exact ⟨fun _ _ _ _ _ => this, fun _ _ _ _ _ => this, fun _ _ _ _ _ => this, fun _ _ _ _ => this⟩
theorem key_bytes (ok : Ok st G) : (∀ s, ∀ v ∈ G.base.kemKey s, v < 256) ∧
    ∀ s, ∀ y ∈ G.base.phasePair s, ∀ v ∈ y.2, v < 256 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, -, -, -, -, h2, -⟩ := ok.2.2.2.2.1 _ (like fun _ => 0)
  refine ⟨fun s => ?_, fun s y hy => ?_⟩
  · obtain ⟨k, -, e⟩ := WP.spec_imp_exists (h1 (Outside.wideArr s))
    rw [Outside.wide_wideArr] at e
    exact (show Rust.nats k.val = G.base.kemKey s from e) ▸ Log.Proof.nats_lt _
  · obtain ⟨k, -, e⟩ := WP.spec_imp_exists (h2 (keyArr s))
    rw [Refine.Seed.Proof.Games.key_keyArr] at e
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 ((show _ = G.base.phasePair s from e).trans hy)
    exact Log.Proof.nats_lt _
theorem valid_key (ok : Ok st G) (s : Wide) : G.base.kemValid (ofBlock ((kem G).keygen s).1) := by
  show G.base.kemValid (ofBlock (toBlock 1568 (G.base.kemKey s)))
  rw [ofBlock_toBlock (ok.2.2.1.1 s).1 ((key_bytes ok).1 s)]
  exact (ok.2.2.1.1 s).2
theorem encaps_some {ek : Block 1568} (h : G.base.kemValid (ofBlock ek)) (c : Key) : ((kem G).encaps ek c).1.isSome := by
  show (if G.base.kemValid (ofBlock ek) then _ else _ : Ct × Key).1.isSome
  rw [if_pos h]; rfl
theorem joinKey_spec (ok : Ok st G) {sd : Pr ⊕ Party → Key} {ρ : Pr} {u : List ℕ}
    (h : joinKey st G (keysOf G sd) ρ = some u) : u.length = vkLen st ∧ ∀ v ∈ u, v < 256 := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ha, ne⟩ := Option.filter_eq_some_iff.1 ha
  have ea : ((G.base.phasePair (sd (.inl ρ))).map (·.2)).getD [] = a := Option.some.inj ha
  have pa : a.length = 2592 ∧ ∀ v ∈ a, v < 256 := by
    rcases hp : G.base.phasePair (sd (.inl ρ)) with _ | y <;> rw [hp] at ea <;> subst ea
    · simp at ne
    · exact ⟨ok.2.2.1.2.2.1 _ _ hp, (key_bytes ok).2 _ _ hp⟩
  unfold vkLen
  split_ifs at h ⊢
  · exact Option.some.inj h ▸ pa
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by rw [List.length_append, pa.1, ok.2.2.1.2.2.1 _ _ hb],
      List.forall_mem_append.2 ⟨pa.2, (key_bytes ok).2 _ _ hb⟩⟩

/-! ## The two machines' sets -/
theorem dom_map {α β : Type} (x : F → Option α) (f : F → α → β) :
    dom (p := model st) () (fun j => (x j).map (f j)) = dom (p := model st) () x := by
  unfold dom; simp only [Option.isSome_map]
theorem members_down (H : Calls) (π : Process) (m : Member (model st) (τ st G)) :
    _root_.Seed.Session.members (env H st π) (down vk z m) = dom (p := model st) () m.joins := dom_map _ fun _ => _
theorem dealers_down (H : Calls) (π : Process) (m : Member (model st) (τ st G)) :
    _root_.Seed.Session.dealers (env H st π) (down vk z m) = dom (p := model st) () m.counted := dom_map _ fun _ => _
theorem missing_down (H : Calls) (π : Process) {r m : Member (model st) (τ st G)} (e : Env (model st) (τ st G))
    (h : dom (p := model st) () r.counted = dom (p := model st) () m.counted) :
    _root_.Seed.Session.missing (env H st π) (down vk z r) = _root_.Seed.Session.missing e m := by
  unfold _root_.Seed.Session.missing
  rw [dealers_down, h]
  rfl
theorem turn_turn (M : Finset F) (i : F) (d : F → Dig) : turn z M i (turn z M i d) = d := funext fun j => by
  unfold turn
  split
  · exact Equiv.swap_apply_self ..
  · rfl
theorem digestsOf_parties (hs : SetupOk st) (H : Calls) (f : List ℕ → Dig) (g : F → List ℕ) (j : F) :
    digestsOf H st (((parties st).map g).map f) j = if j ∈ parties st then f (g j) else H.part [] := by
  unfold digestsOf
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, parties_getElem? hs ‹_›]; rfl
  · rfl
theorem partIn_part (hs : SetupOk st) {m : Member (model st) (τ st G)} (h : number m.last < 7) :
    ∀ o : Option (Part (model st) (τ st G)), (∀ a ∈ o, a.1.isSome) →
      partIn m (partBytes (st := st) (o.map fun a => (ctBytes a.1, a.2))) = .part o
  | none, _ => by unfold partIn; rw [if_pos h]; rfl
  | some (none, _), e => by cases e _ rfl
  | some (some b, r), _ => by
    have hc := ofBlock_length b
    rw [Option.map_some]
    dsimp only
    rw [ctBytes_some]
    unfold partIn
    rw [if_pos h, partBytes, if_pos hc, if_pos (by rw [List.length_append]; omega), List.drop_left' hc,
      restOf_restBytes hs, List.take_left' hc]
    rw [ctOf_ofBlock]
    rfl
theorem partIn_slice (hs : SetupOk st) {m : Member (model st) (τ st G)} (h : ¬ number m.last < 7)
    (ht : st.t.val ≤ (dom (p := model st) () m.counted).card) (o : Option (Columns st → F))
    (ho : ∀ y ∈ o, ∀ c, width st (dom (p := model st) () m.counted).card ≤ c.val → y c = 0) :
    partIn m (sliceBytes (dom (p := model st) () m.counted).card o) = .slice o := by
  have hn := hs.2.1
  have := slice_back hs ht (((Finset.card_le_card (Finset.filter_subset ..)).trans (committee_card hs).le).trans
    (by omega)) o ho
  unfold partIn
  rw [if_neg h]
  split
  · rename_i e
    rw [e, unpackF_nil (width_pos hs ht)] at this
    rw [← this]; rfl
  · rcases o with _ | y
    · exact absurd rfl ‹_›
    · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 this
      rw [hl]; rfl
theorem read_spread' (hs : SetupOk st) {H : Calls} {π : Process} {r : Member (model st) (types st)} {i a s pt ps}
    (hl : r.last = some .spread) (hp : ps ≠ []) {y : _root_.Seed.Session.Shown (model st)}
    (hy : ∀ i, i.2.1 ∉ _root_.Seed.Session.missing (env H st π) r → y i = 0) :
    ∃ u, bodyOf H st π r i ⟨a, ps, packF (shownList (_root_.Seed.Session.missing (env H st π) r) y), s, pt, false⟩ =
      some (.spread (some (digestsOf H st ps, y)), u) := by
  unfold bodyOf
  rw [hl]
  dsimp only
  rw [if_neg fun k => hp k.1, unpackF_packF _ (shownList_length hs _ _), Option.map_some, Option.getD_some,
    shownFrom_shownList hs hy]
  exact ⟨_, rfl⟩
end Back

/-- What a reader needs of the post y, which ρ made as it reached the state m. -/
def Back (vk : Pr ⊕ Party → Vk) (z : Z st G) (T : Posts) (x : Secrets (frame st G)) (ρ : Pr)
    (m : Member (model st) (τ st G)) (y : Post (model st) (τ st G)) : Prop :=
  let head := headOf vk z T m ρ y
  y.1 = _root_.Seed.Session.context (qz z x) (ez z x ρ m.joins) m ∧ (∀ v ∈ head, v < 256) ∧
  Log.Proof.Formed st.n.val head ∧ head.getD 0 0 = number m.last ∧
  ∀ (r : Member (model st) (τ st G)) π (s : Log.Message), r.last = m.last →
    (2 ≤ number m.last → number m.last ≤ 9 → r.joins = m.joins) →
    (5 ≤ number m.last → number m.last ≤ 9 → dom (p := model st) () r.counted = dom (p := model st) () m.counted) →
    s.parts = Log.digestsIn head (head.getD 1 0) → s.body = head.drop (2 + 48 * head.getD 1 0) →
    readUp vk z T r π (G.point ρ) s = some y.2.1

namespace Back
/-- The head of a post is its step, the digests of its parts and its body. -/
theorem assemble (hs : SetupOk st) {ρ : Pr} {m : Member (model st) (τ st G)} {y : Post (model st) (τ st G)}
    {body : List ℕ} {ps : List (List ℕ)}
    (hb : bodyBytes (reading vk z T m) st (proc G ρ 0) (down vk z m)
      (bodyDown vk z (dom (p := model st) () m.joins) (G.point ρ) y.2.1) = body) (hps : partsOf vk z T m ρ y = ps)
    (hc : y.1 = _root_.Seed.Session.context (qz z x) (ez z x ρ m.joins) m) (hp : ps.length = 0 ∨ ps.length = st.n.val)
    (hv : ∀ v ∈ body, v < 256)
    (hr : ∀ (r : Member (model st) (τ st G)) π a s pt, r.last = m.last →
      (2 ≤ number m.last → number m.last ≤ 9 → r.joins = m.joins) →
      (5 ≤ number m.last → number m.last ≤ 9 → dom (p := model st) () r.counted = dom (p := model st) () m.counted) →
      ∃ b u, bodyOf (reading vk z T r) st (proc G π 0) (down vk z r) (G.point ρ)
        ⟨a, ps.map (reading vk z T m).part, body, s, pt, false⟩ = some (b, u) ∧
        bodyUp vk z (dom (p := model st) () r.joins) (G.point ρ) b = y.2.1) : Back vk z T x ρ m y := by
  have hn := hs.2.1
  have e : headOf vk z T m ρ y =
      [number m.last, ps.length] ++ (ps.map (reading vk z T m).part).flatMap Log.bytesOf ++ body := by
    rw [SessionTop.headOf, hb, hps, Log.Proof.headOf_eq, Nat.mod_eq_of_lt (by omega)]
  have fl : ([number m.last, ps.length] ++ (ps.map (reading vk z T m).part).flatMap Log.bytesOf).length =
      2 + 48 * ps.length := by rw [List.length_append, Log.Proof.flat_length, List.length_map]; rfl
  unfold Back
  dsimp only
  rw [e]
  have c : ([number m.last, ps.length] ++ (ps.map (reading vk z T m).part).flatMap Log.bytesOf ++ body).getD 1 0 =
      ps.length := rfl
  refine ⟨hc, ?_, ⟨by simp, by rw [c]; exact hp, by rw [c, List.length_append, fl]; omega⟩, rfl,
    fun r π s h1 h2 h3 h4 h5 => ?_⟩
  · refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, fun v w => ?_⟩, hv⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨?_, by omega⟩
      rcases m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [number]
    · obtain ⟨d, -, w⟩ := List.mem_flatMap.1 w
      exact bytesOf_lt d v w
  · obtain ⟨a, pa, bo, sg, pt, tw⟩ := s
    dsimp only at h4 h5
    rw [c, List.drop_left' fl] at h5
    rw [c, ← List.length_map (reading vk z T m).part, Log.Proof.digestsIn_flat] at h4
    subst h4 h5
    obtain ⟨b, u, k1, k2⟩ := hr r π a sg pt h1 h2 h3
    have : bodyOf (reading vk z T r) st (proc G π 0) (down vk z r) (G.point ρ)
        ⟨a, ps.map (reading vk z T m).part, bo, sg, pt, tw⟩ = some (b, u) := k1
    rw [readUp, this, Option.map_some, k2]

theorem me_eq (ρ : Pr) : ((proc G ρ 0).me : F) = G.point ρ := ZMod.natCast_zmod_val (G.point ρ)
theorem present_lt {α : Type} {x : F → Option α} {g : F × α → List ℕ} 
    (h : ∀ y, y.1 ∈ parties st → x y.1 = some y.2 → ∀ v ∈ g y, v < 256) :
    ∀ v ∈ (present (parties st) x).flatMap g, v < 256 := fun v hv => by
  obtain ⟨y, hy, hv⟩ := List.mem_flatMap.1 hv
  exact h y (mem_present.1 hy).1 (mem_present.1 hy).2 v hv
theorem rest_lt : ∀ r : Option (_root_.Seed.Session.Point (model st) (types st)), ∀ v ∈ restBytes r, v < 256 :=
  opt_lt pointList

open _root_.Seed.Session (Types settle plain fileOf missing) in
theorem settle_cases {S U V P : Type} {p : _root_.Seed.Setup F S U V P} {τ : Types} {q : Plan p τ} {e : Env p τ}
    {m m' : Member p τ} {y : Post p τ} (h : settle q e m = some (m', y)) : ∃ m : Member p τ,
    (missing e m = ∅ ∧ m' = { m with last := some .echo } ∧
      y = (.echoed (echoCtx q e m), .echo, fun _ => none, fun _ => none)) ∨
    (missing e m ≠ ∅ ∧ m' = { m with last := some .file } ∧
      y = (.counted (countedCtx q e m), .file (fileOf q e m), fun _ => none, fun _ => none)) := by
  unfold settle plain at h
  dsimp only at h
  split_ifs at h with k1 k2 <;> cases h
  · exact ⟨_, .inl ⟨k2, rfl, rfl⟩⟩
  · exact ⟨_, .inr ⟨k2, rfl, rfl⟩⟩

open _root_.Seed.Session (settle plain fileOf Whole missing) in
theorem settle_back (ok : Ok st G) {ρ : Pr} {J} {m m' : Member (model st) (τ st G)} {y : Post (model st) (τ st G)}
    (e : settle (qz z x) (ez z x ρ J) m = some (m', y)) : (∀ j, y.2.2.1 j = none) ∧ Back vk z T x ρ m' y := by
  have hs := ok.2.1
  obtain ⟨m, ⟨k2, rfl, rfl⟩ | ⟨k2, rfl, rfl⟩⟩ := settle_cases e <;> refine ⟨fun _ => rfl, ?_⟩
  · refine assemble hs (body := []) (ps := []) rfl rfl rfl (.inl rfl) nofun fun r π a s pt h1 _ _ =>
      ⟨.echo, (none, none), ?_, rfl⟩
    unfold bodyOf
    rw [show (down vk z r).last = some .echo from h1]
    exact if_pos ⟨rfl, rfl⟩
  refine assemble hs (body := fileBytes (fileDown (fileOf (qz z x) (ez z x ρ J) m))) (ps := []) rfl rfl rfl (.inl rfl)
    (present_lt fun y _ hy => List.forall_mem_append.2 ⟨?_, packF_lt _⟩) fun r π a s pt h1 _ h3 =>
      ⟨.file (fileDown (fileOf (qz z x) (ez z x ρ J) m)), _, read_file hs h1 _ ?_, ?_⟩
  · obtain ⟨u, -, hu⟩ := Option.map_eq_some_iff.1 hy
    rw [← hu]
    exact ctBytes_lt _
  · rw [missing_down (m := m) _ _ (ez z x ρ J) (h3 (show 5 ≤ 5 by omega) (show 5 ≤ 9 by omega))]
    by_cases w : Whole (ez z x ρ J) m
    · refine .inr ⟨k2, fun j => ?_, fun j y hy => ?_⟩
      · unfold fileDown fileOf
        rw [Option.isSome_map]
        split
        · exact ⟨fun _ => ‹_ ∧ _›.1, fun _ => rfl⟩
        · exact ⟨nofun, fun k => absurd (And.intro k w) ‹_›⟩
      · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hy
        obtain ⟨k, hu⟩ := Option.ite_none_right_eq_some.1 hu
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (encaps_some (valid_key ok (x.1 (.inr ((model st).party () j))))
          ((ez z x ρ J).fileCoins (runOf (qz z x) (ez z x ρ J) m) j))
        have : u.1 = some b := by rw [← Option.some.inj hu]; exact hb
        dsimp only
        rw [this, ctBytes_some, ofBlock_length]
    · exact .inl fun j => congrArg (Option.map _) (if_neg fun k => w k.2)
  · refine congrArg Body.file (funext fun j => ?_)
    unfold fileUp fileDown
    rw [Option.map_map]
    cases fileOf (qz z x) (ez z x ρ J) m j
    · rfl
    · exact congrArg some (Prod.ext (ctOf_ctBytes _) rfl)
end Back

open Back _root_.Seed.Session in
/-- An honest part holds a ciphertext and goes to a party, and an honest post reads back unless a part has the digest of
no part or of a failing one. -/
theorem back (ok : Ok st G) {sd : Pr ⊕ Party → Key} (hvk : vk = keysOf G sd) (ap : Apart st G vk) {ρ : Pr}
    {m m' : Member (model st) (τ st G)} {i : Inbox (model st) (τ st G)} {y : Post (model st) (τ st G)}
    (hm' : Good G m') (hk : m.last = none → joinKey st G vk ρ ≠ none)
    (e : _root_.Seed.Session.round (qz z x) (ez z x ρ
      (if m.last = some .join then joinList (w := frame st G) () i else m.joins)) m i = some (m', y)) :
    (∀ j, ∀ a ∈ y.2.2.1 j, j ∈ parties st ∧ a.1.isSome) ∧
    ((∀ j, ∀ a ∈ y.2.2.1 j, z.hash (.part (some a)) ∉ [absent z, failing z True, failing z False]) →
      Back vk z T x ρ m' y) := by
  have hs := ok.2.1
  have hn := hs.2.1
  have none' {y : Post (model st) (τ st G)} {P : Prop} (k : (∀ j, y.2.2.1 j = none) ∧ Back vk z T x ρ m' y) :
      (∀ j, ∀ a ∈ y.2.2.1 j, j ∈ parties st ∧ a.1.isSome) ∧ (P → Back vk z T x ρ m' y) :=
    ⟨fun j a h => (by rw [k.1 j] at h; cases h), fun _ => k.2⟩
  generalize (if m.last = some .join then joinList (w := frame st G) () i else m.joins) = J at e
  unfold _root_.Seed.Session.round at e
  rcases hl : m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [hl] at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (hk hl)
    obtain ⟨u1, u2⟩ := joinKey_spec ok (hvk ▸ hu)
    refine none' ⟨fun _ => rfl, assemble hs (body := ofBlock ((kem G).keygen (x.1 (.inl ρ))).1 ++ u) (ps := [])
      ?_ rfl rfl (.inl rfl) (List.forall_mem_append.2 ⟨ofBlock_lt _, u2⟩) fun r π a s pt h1 _ _ =>
        ⟨_, _, read_join h1 (ofBlock_length _) (valid_key ok _) u1, ?_⟩⟩
    · exact congrArg (ofBlock ((kem G).keygen (x.1 (.inl ρ))).1 ++ ·) (congrArg (Option.getD · []) hu)
    · have h : ∃ π, joinKey st G vk π = some u := ⟨ρ, hu⟩
      have : nameOf st G vk u = .inl ρ := by rw [nameOf, dif_pos h, ap _ _ _ h.choose_spec hu]
      exact congrArg₂ Body.join (toBlock_ofBlock _) this
  · obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
    rw [e1] at e2
    subst e2
    have l : m'.last = some .deal := by rw [← e1]
    have made : ∀ j, ∀ a ∈ parts (qz z x) (ez z x ρ J) m' j,
        j ∈ (dom (p := model st) () m'.joins).erase (G.point ρ) ∧ a.1.isSome := fun j a h => by
      obtain ⟨k, h⟩ := Option.ite_none_right_eq_some.1 h
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hc
      obtain ⟨k1, k2⟩ := (@Finset.mem_erase _ (_) ..).1 k
      exact ⟨Finset.mem_erase.2 ⟨k1, k2⟩, encaps_some (hm'.valid j k' hk') _⟩
    refine ⟨fun j a h => ⟨(mem_parties hs).2 ((mem_committee hs).1
      (Finset.mem_filter.1 (Finset.mem_erase.1 (made j a h).1).2).1), (made j a h).2⟩, fun mk => ?_⟩
    refine assemble hs (body := packF (responses (st := st) (dom (p := model st) () m'.joins) (G.point ρ)
        (turn z (dom (p := model st) () m'.joins) (G.point ρ) (dealing (qz z x) (ez z x ρ J) m').1,
          (dealing (qz z x) (ez z x ρ J) m').2)).flatten)
      (ps := (parties st).map fun j => partBytes (st := st)
        ((parts (qz z x) (ez z x ρ J) m' j).map fun a => (ctBytes a.1, a.2))) ?_ rfl ?_
      (.inr (by rw [List.length_map, parties_length])) (packF_lt _) fun r π a s pt h1 h2 _ => ?_
    · show packF (responses (st := st) (_root_.Seed.Session.members _ _) _ _).flatten = _
      rw [members_down, me_eq]
    · unfold _root_.Seed.Session.context
      rw [l]
      rfl
    have h2 := h2 (by rw [l]; decide) (by rw [l]; decide)
    refine ⟨_, _, read_deal (h1.trans l) (by rw [List.length_map, List.length_map, parties_length])
      ((members_down ..).trans (by rw [h2])) _ (funext fun j => ?_) fun j hj => if_neg fun k => hj ?_, ?_⟩
    · have nil : (reading vk z T r).part [] = absent z :=
        congrArg z.hash (partIn_part hs (by rw [h1, l]; decide) none nofun)
      have own : (reading vk z T m').part (partBytes (st := st)
          ((parts (qz z x) (ez z x ρ J) m' j).map fun a => (ctBytes a.1, a.2))) =
          z.hash (.part (parts (τ := τ st G) (qz z x) (ez z x ρ J) m' j)) :=
        congrArg z.hash (partIn_part hs (by rw [l]; decide) _ fun a h => (made j a h).2)
      have tn : turn z (dom (p := model st) () m'.joins) (G.point ρ) (dealing (qz z x) (ez z x ρ J) m').1 j =
          z.hash (.part (parts (τ := τ st G) (qz z x) (ez z x ρ J) m' j)) := by
        unfold turn
        split
        · rename_i k
          obtain ⟨k1, k2⟩ := Finset.mem_erase.1 k
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 k2).2
          obtain ⟨w, ep⟩ := parts_some (qz z x) (e := ez z x ρ J) k2 k1 hc
          have := mk j _ ep
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
          show Equiv.swap _ _ (z.hash (.part (parts (τ := τ st G) (qz z x) (ez z x ρ J) m' j))) = _
          rw [ep]
          refine Equiv.swap_apply_of_ne_of_ne this.1 ?_
          by_cases f : j ∈ following st.f.val (dom (p := model st) () m'.joins) (G.point ρ)
          · rw [eq_true f]; exact this.2.1
          · rw [eq_false f]; exact this.2.2
        · rfl
      rw [digestsOf_parties hs, own, nil]
      dsimp only
      rw [tn]
      split
      · rfl
      · rw [parts_none _ fun k => ‹j ∉ _› ((mem_parties hs).2 ((mem_committee hs).1 (Finset.mem_filter.1 k).1))]; rfl
    · rcases (@Finset.mem_insert _ (_) ..).1 k with k | k
      · exact k ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 k)
    · rw [h2]
      exact congrArg (fun d => Body.deal (d, _)) (turn_turn ..)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine none' ⟨fun _ => rfl, assemble hs (ps := []) rfl rfl rfl (.inl rfl) (fun v hv => ?_)
      fun r π a s pt h1 h2 _ => ⟨_, _, read_state h1 ((members_down ..).trans ((congrArg (dom (p := model st) ())
        (h2 (show 2 ≤ 3 by omega) (show 3 ≤ 9 by omega))).trans (members_down ..).symm)) _ fun j hj => ?_, rfl⟩⟩
    · obtain ⟨j, -, hv⟩ := List.mem_flatMap.1 hv
      split at hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · split <;> omega
        · exact bytesOf_lt _ v hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · omega
        · rw [List.eq_of_mem_replicate hv]; omega
    · rw [members_down] at hj
      have : receive (qz z x) (ez z x ρ J) m i j = none := by
        unfold receive
        split
        · exact if_pos hj
        · rfl
      rw [this]; rfl
  · replace e : answered (qz z x) (ez z x ρ J) (tallied (qz z x) (ez z x ρ J) m i) = some (m', y) := e
    generalize tallied (qz z x) (ez z x ρ J) m i = m at e
    unfold answered at e
    split_ifs at e
    · exact none' (settle_back ok e)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine none' ⟨fun _ => rfl, assemble hs (ps := []) rfl rfl rfl (.inl rfl) (present_lt fun y hy _ => ?_)
      fun r π a s pt h1 _ _ => ⟨_, _, read_answer hs h1 _ fun j hj => ?_, rfl⟩⟩
    · have := (mem_parties hs).1 hy
      refine List.forall_mem_cons.2 ⟨by omega, List.forall_mem_append.2 ⟨fun v hv => ?_,
        List.forall_mem_append.2 ⟨?_, rest_lt _⟩⟩⟩
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
        exact (y.2.1 k).isLt
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        omega
    · exact (@ite_eq_right_iff _ _ (_) ..).2 fun _ =>
        congrArg (Option.map _) (parts_none _ fun k => hj (Finset.mem_filter.1 k).1)
  · exact none' (settle_back ok e)
  · unfold echo at e
    dsimp only at e
    split_ifs at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine none' ⟨fun _ => rfl, assemble hs (body := []) (ps := []) rfl rfl rfl (.inl rfl) nofun
      fun r π a s pt h1 _ _ => ⟨.echo, (none, none), ?_, rfl⟩⟩
    unfold bodyOf
    rw [show (down vk z r).last = some .echo from h1]
    exact if_pos ⟨rfl, rfl⟩
  · obtain ⟨-, e⟩ := Option.ite_none_left_eq_some.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact none' ⟨fun _ => rfl, assemble hs (ps := []) rfl rfl rfl (.inl rfl) (opt_lt (List.ofFn (n := 246)) _)
      fun r π a s pt h1 _ _ => ⟨_, _, read_coin h1 _, rfl⟩⟩
  · obtain ⟨W, -, e⟩ := Option.map_eq_some_iff.1 e
    dsimp only at e
    by_cases w : Whole (ez z x ρ J) m
    · simp only [if_pos w] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have ht : st.t.val ≤ (dom (p := model st) () m.counted).card := hm'.dealt (show 5 ≤ 8 by omega)
      refine none' ⟨fun _ => rfl, assemble hs
        (body := packF (shownList (missing (ez z x ρ J) m) (shownOf (qz z x) (ez z x ρ J) m (W 0))))
        (ps := (parties st).map fun j => sliceBytes (dom (p := model st) () m.counted).card
          (slices (qz z x) (ez z x ρ J) m (W 0) j)) ?_ ?_ rfl (.inr (by rw [List.length_map, parties_length]))
        (packF_lt _) fun r π a s pt h1 _ h3 => ?_⟩
      · simp only [bodyDown, bodyBytes, Option.map_some, Option.getD_some]
        rw [missing_down (m := m) (r := { m with last := some .spread, coin := some (W 0) }) _ _ (ez z x ρ J) rfl]
      · exact congrArg (fun M : Finset F => (parties st).map fun j => sliceBytes M.card
          (slices (qz z x) (ez z x ρ J) m (W 0) j)) (dealers_down ..)
      have hX := missing_down (vk := vk) (z := z) (m := m) (reading vk z T r) (proc G π 0) (ez z x ρ J)
        (h3 (show 5 ≤ 8 by omega) (show 8 ≤ 9 by omega))
      obtain ⟨u, hu⟩ := read_spread' hs (H := reading vk z T r) (π := proc G π 0) (r := down vk z r) (i := G.point ρ)
        (a := a) (s := s) (pt := pt) (ps := ((parties st).map fun j => sliceBytes
          (dom (p := model st) () m.counted).card (slices (qz z x) (ez z x ρ J) m (W 0) j)).map
          (reading vk z T { m with last := some .spread, coin := some (W 0) }).part) h1 (fun k => by
            have := congrArg List.length k
            rw [List.length_map, List.length_map, parties_length] at this
            exact absurd this (by have := hs.1; simp; omega))
        (y := shownOf (qz z x) (ez z x ρ J) m (W 0)) fun i hi => if_neg (hX ▸ hi)
      rw [hX] at hu
      refine ⟨_, u, hu, congrArg (fun d => Body.spread (some (d, _))) (funext fun j => ?_)⟩
      rw [digestsOf_parties hs]
      split
      · refine congrArg z.hash (partIn_slice hs (m := { m with last := some .spread, coin := some (W 0) })
          (show ¬ 8 < 7 by omega) ht _ fun y hy c hc => ?_)
        obtain ⟨-, hy⟩ := Option.ite_none_right_eq_some.1 hy
        obtain rfl := Option.some.inj hy
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        show _ * (ite (c.val < width st (dom (p := model st) () m.counted).card) _
          (0 : _root_.Seed.Session.Entries (model st) →ₗ[F] F)) _ = 0
        rw [if_neg (by dsimp only at hc; omega), LinearMap.zero_apply, mul_zero]
      · rw [show slices (qz z x) (ez z x ρ J) m (W 0) j = none from if_neg fun k =>
          ‹j ∉ _› ((mem_parties hs).2 ((mem_committee hs).1 (Finset.mem_filter.1 k).1))]
        show z.hash (partIn r []) = _
        unfold partIn
        rw [if_neg (by rw [h1]; exact (show ¬ 8 < 7 by omega)), if_pos rfl]
        rfl
    · simp only [if_neg w] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine none' ⟨fun _ => rfl, assemble hs (body := []) (ps := []) rfl rfl rfl (.inl rfl) nofun
        fun r π a s pt h1 _ _ => ⟨.spread none, (none, none), ?_, rfl⟩⟩
      unfold bodyOf
      rw [show (down vk z r).last = some .spread from h1]
      exact if_pos ⟨rfl, rfl⟩
  · obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, e2⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨o, ho, rfl⟩ : ∃ o : Option (Columns st → F),
        (∀ y ∈ o, ∀ c, width st (dom (p := model st) () m.counted).card ≤ c.val → y c = 0) ∧
        y = (.echoed (echoCtx (qz z x) (ez z x ρ J) m), .gather o, fun _ => none, fun _ => none) := by
      refine ⟨_, fun y hy c hc => ?_, e2.symm⟩
      obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hV
      exact List.getD_eq_default _ _ (by rw [(decode_sound hU).1]; exact hc)
    have ht : st.t.val ≤ (dom (p := model st) () m.counted).card := hm'.dealt (show 5 ≤ 9 by omega)
    refine none' ⟨fun _ => rfl, assemble hs (body := sliceBytes (dom (p := model st) () m.counted).card o) (ps := [])
      (congrArg (fun M : Finset F => sliceBytes M.card o) (dealers_down ..)) rfl rfl (.inl rfl) (opt_lt _ o)
      fun r π a s pt h1 _ h3 => ⟨.gather o, (none, none), ?_, rfl⟩⟩
    unfold bodyOf
    rw [show (down vk z r).last = some .gather from h1]
    dsimp only
    rw [dealers_down, h3 (show 5 ≤ 9 by omega) (show 9 ≤ 9 by omega)]
    exact congrArg (fun y => some (Body.gather y, _, _)) (slice_back hs ht
      (((Finset.card_le_card (Finset.filter_subset ..)).trans (committee_card hs).le).trans (by omega)) _ ho)
  · obtain ⟨W, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨g, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact none' ⟨fun _ => rfl, assemble hs (ps := []) rfl rfl rfl (.inl rfl) (bytesOf_lt _)
      fun r π a s pt h1 _ _ => ⟨_, _, read_show h1 _, rfl⟩⟩
  · cases e

end Refine.Seed.SessionTop.Proof.Cells
