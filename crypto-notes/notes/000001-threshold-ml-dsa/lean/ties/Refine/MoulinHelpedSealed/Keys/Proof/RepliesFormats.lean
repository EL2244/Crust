import Refine.MoulinHelpedSealed.Proof.RepliesTurn
import Refine.MoulinHelpedSealed.Proof.FormatsSteps
import Refine.MoulinHelped.Proof.Key.Whole
/-! # The formats of the rounds of key generation in helped Moulin -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Classical Finset Function Common MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped.Sessions (Mac)
open Refine.Helped (Tables Here RoundOk Flies Sound isListed isTagged partyList mem_olds)
open MoulinHelped.Linking MoulinHelped.Linking.Core
variable {G : Setup} {V : Type} {X : Tables} {H : Here G} {f : Face G} {N : Setting G V} {t : MoulinHelped.Task G} {i j : Party G} {ρ : ℕ}
  {x : Cut G} {c p : Bytes} {d : ℕ} {g : MoulinHelped.Field G} {l : Link G}

/-- The fields with tags. -/
def Tagging (t : MoulinHelped.Task G) (g : MoulinHelped.Field G) : Prop := let S := t.partyList
  g = .batched "Tz" (false, 1536) ∨ (∃ w ∈ ["dealt", "locked", "stored"], g = .echo w S S) ∨ g = .echo "gate" S S [(false, 8), (true, 16)] [(false, 24), (false, 8)] ∨
    g = .echo "omega" S S [(false, 12)] ∨ g = .echo "T" S S [(false, t.groups 1536), (false, 2), (false, 21), (true, 21)] ∨
    ∃ x ∈ [("coin", 1), ("tag key", 2), ("tag gap", 1), ("tag test", 1)], g = .echo x.1 S S (List.replicate x.2 [(false, 8), (true, 16)]).flatten
theorem rounds_key (ht : t = .keygen ρ) (n : ℕ) : let F := t.rounds.getD n []
    (∀ g ∈ F, isTagged g → Tagging t g) ∧ (F.filter isTagged).length ≤ 1 ∧ (n ≠ 0 → ∀ g ∈ F, ¬ (g matches .nonces) ∧ ¬ (g matches .ciphertexts ..)) ∧
      ∀ S, .octets S ∉ F := by
  intro F
  by_cases c : t.rounds.length ≤ n
  · rw [show F = [] from List.getD_eq_default _ _ c]; simp
  have e : F = t.rounds.getD n [] := rfl
  clear_value F
  rw [ht] at c e
  simp only [Task.rounds, checkRounds, tagTestRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil, ← ht] at c e
  have : n < 32 := by omega
  interval_cases n <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at e <;> subst e <;> simp [Tagging, isTagged, List.filter_cons]
theorem no_octets (ht : t = .keygen ρ) (n S) : .octets S ∉ t.rounds.getD n [] := (rounds_key ht n).2.2.2 S
theorem later_key (ht : l.task = .keygen ρ) (hz : l.attempts = 0) (n0 : l.n ≠ 0) : Later l := by
  have := (rounds_key ht l.n).2.2.1 n0
  rwa [show l.task.rounds.getD l.n [] = l.fields from (if_pos hz).symm] at this
theorem form_image (n : ℕ) : formOf (text "T") (Form.size [(false, n), (false, 2), (false, 21), (true, 21)]) = [(false, n), (false, 2), (false, 21), (true, 21)] := by
  rw [formOf, if_pos rfl, show 8 * (Form.size [(false, n), (false, 2), (false, 21), (true, 21)] - 188) / 44 = n by simp [Form.size, width]; omega]
theorem knows_key (ht : l.task = .keygen ρ) (hz : l.attempts = 0) (hp : l.picks = []) : Knows l := by
  obtain ⟨a, b, -⟩ := rounds_key ht l.n
  rw [show l.task.rounds.getD l.n [] = l.fields from (if_pos hz).symm] at a b
  have t1 : ∀ w ∈ ["dealt", "locked", "stored", "omega", "Tz"], (text w ≠ text "T" ∧ text w ≠ text "gate") ∧ (text w).take 1 ≠ text "w" ∧ (text w).length < 2 ^ 64 := by decide
  have t2 : (text "gate").length < 2 ^ 64 ∧ (text "T").length < 2 ^ 64 := by decide
  have t3 : ∀ x ∈ [("coin", 1), ("tag key", 2), ("tag gap", 1), ("tag test", 1)], formOf (text x.1) (Form.size (List.replicate x.2 [(false, 8), (true, 16)]).flatten) =
      (List.replicate x.2 [(false, 8), (true, 16)]).flatten ∧ (text x.1).length < 2 ^ 64 := by decide
  refine ⟨fun g hg g' hg' u u' => Refine.Helped.only_one b hg hg' u u', fun g hg u j e => ?_, fun g hg => ?_, fun g hg u i hi j _ ne => ?_, fun g hg u => ?_, by rw [ht]; rfl⟩
  · rw [hp, List.append_nil]
    rcases a g hg u with rfl | ⟨w, hw, rfl⟩ | rfl | rfl | rfl | ⟨x, hx, rfl⟩
    · exact back_form (form_plain (t1 "Tz" (by simp)).1 (t1 "Tz" (by simp)).2.1 _) e
    · have := t1 w (by simp at hw ⊢; tauto)
      simpa [formAt, Field.entry, nameOf] using back_nil this.1 this.2.1 e (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> decide)
    · simp only [formAt, Field.entry, nameOf]; split_ifs <;> exact back_form (by rw [formOf, if_neg (by decide)]; simp [Form.size, width]) e
    · simpa [formAt, Field.entry, nameOf] using back_form (form_plain (t1 "omega" (by simp)).1 (t1 "omega" (by simp)).2.1 12) e
    · simpa [formAt, Field.entry, nameOf] using back_form (form_image (l.task.groups 1536)) e
    · simp only [formAt, Field.entry, nameOf, ite_self, List.append_nil]; exact back_form (t3 x hx).1 e
  · rw [hp, List.append_nil]
    by_cases u : isTagged g
    · rcases a g hg u with rfl | ⟨w, hw, rfl⟩ | rfl | rfl | rfl | ⟨x, hx, rfl⟩
      exacts [(t1 "Tz" (by simp)).2.2, (t1 w (by simp at hw ⊢; tauto)).2.2, t2.1, (t1 "omega" (by simp)).2.2, t2.2, (t3 x hx).2]
    · have : nameOf g = "" := by cases g <;> first | rfl | exact absurd rfl u
      rw [this]; decide
  · have m1 : i ∈ l.task.partyList := mem_olds.2 (Task.holders_subset _ hi)
    rcases a g hg u with rfl | ⟨w, hw, rfl⟩ | rfl | rfl | rfl | ⟨x, hx, rfl⟩ <;> exact (List.mem_erase_of_ne ne.symm).2 m1
  · rcases a g hg u with rfl | ⟨w, hw, rfl⟩ | rfl | rfl | rfl | ⟨x, hx, rfl⟩ <;> exact sort_toFinset ..

/-! ## Lengths -/
theorem round_key (ht : t = .keygen ρ) (d : ℕ) : roundAt t d = (t, t.rounds.getD d []) := by subst ht; simp [roundAt, Task.slots]
theorem fits_key (ht : t = .keygen ρ) (h : Sound t) {n : ℕ} (hn : 2 ≤ n) (i : Party G) (o : ℕ) : ((t.rounds.getD n []).map (partSize t i o)).sum ≤ 2 ^ 25 - 48 := by
  by_cases c : t.rounds.length ≤ n
  · rw [List.getD_eq_default _ _ c]; simp
  have k := h.lengths; have ol := h.olds_le
  have e1 : (t.partyList.erase i).length ≤ 128 := List.length_erase_le.trans ol
  have g2 := Refine.Helped.groups_le t 1536
  have rc : t.receivers = ∅ := by rw [ht]; rfl
  generalize e : t.rounds.getD n [] = F'
  rw [ht] at c e
  simp only [Task.rounds, checkRounds, tagTestRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil, ← ht] at c e
  have : n < 32 := by omega
  interval_cases n <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at e <;> subst e <;>
    simp only [partSize, rc, Field.entry, Field.targets, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.append_nil, if_true, Bool.false_eq_true, if_false, ite_self, List.replicate, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append] <;>
    first | omega | (split_ifs <;> simp only [List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Bool.false_eq_true, if_false, if_true] <;> omega)
theorem body_free (h : ∀ S, .octets S ∉ l.fields) (b : Message G) (o o' : Bytes) (tags) : body l b o tags = body l b o' tags := by
  unfold body
  refine List.flatMap_congr fun g hg => ?_
  cases g <;> first | rfl | exact absurd (List.mem_filter.1 hg).1 (h _)
/-- The code of an inner message is its body. -/
theorem code_key {past : List (Broadcast G)} (ht : t = .keygen ρ) (h : Sound t) (hd : past ≠ []) (y : Inner G) :
    List.ofFn (N.wire.code t i past y) = body (linkAt t (past.length + 1) i) y.1 [] y.2.2 ∧ 48 + (List.ofFn (N.wire.code t i past y)).length ≤ 2 ^ 25 := by
  refine ⟨?_, by rw [List.length_ofFn]; exact N.wire.fits ..⟩
  have no : ∀ S, .octets S ∉ (linkAt t (past.length + 1) i).fields := fun S => by rw [linkAt_fields, round_key ht]; exact no_octets ht _ S
  have fit : (body (linkAt t (past.length + 1) i) {} (List.replicate (64 * t.audits) 0) 0).length ≤ 2 ^ 25 - 48 := by
    rw [body_size, linkAt_task, linkAt_party, linkAt_fields, round_key ht]
    exact (sum_filter_le ..).trans (fits_key ht h (by have := List.length_pos_iff.2 hd; omega) i _)
  have e : N.wire.size t i past = (body (linkAt t (past.length + 1) i) y.1 [] y.2.2).length :=
    (min_eq_left fit).trans (body_length _ _ _ _ _ fun S a => absurd a (no S))
  refine List.ext_getElem (by rw [List.length_ofFn, e]) fun k h1 h2 => ?_
  rw [List.getElem_ofFn]
  exact (congrArg (List.getD · k 0) (body_free no ..)).trans (List.getD_eq_getElem _ _ h2)

/-! ## The tests -/
theorem took_key {O Q β : Type} {R : Q → Type} {a : Run G O O Q R β} {k s b r handed} {τ : Party G → Tagged → Mac}
    (fc : Facing f H) (kn : Knows H.l) (ft : Fitted H) (ok : RoundOk H.l) (bk : H.ReadsBack X) (lt : Later H.l)
    (w : a.wait = some k) (hd : a.log.head? = some (s, b)) (pa : a.party = H.l.party) (last : b.entry a.party = H.l.last.entry a.party)
    (se : s.echo = H.echo ∧ s.lists = H.lists ∧ s.spread = H.spread) (hx : H.l.cut c p = some x)
    (lst : (if s.spread then handed false else r.list) = (H.landingAt X x c).lst)
    (hτ : ∀ j ∈ H.echo.erase H.l.party, ∀ g ∈ H.l.fields, isTagged g → ∀ y : Bytes, y.length ≤ 2 ^ 32 →
      List.ofFn (τ j (.inl (text (nameOf g) ++ H.l.picks, y))) = H.tagAt X (nameOf g) j H.l.party y) :
    let o := Sessions.took a r handed fun j e => decide (tagIn x j = τ j (N.wire.said f j e))
    match H.testAt X c p with
    | .ok x' => x' = x ∧ o = some (.inr (k r (H.landingAt X x c).lst))
    | .error _ => ∃ z, o = some (.inl z) := by
  intro o
  have eo : o = some (if H.lists ∧ (H.landingAt X x c).lst H.l.party ≠ H.l.last.entry H.l.party then .inl .quiet else
      ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min.elim (.inr (k r (H.landingAt X x c).lst)) (.inl <| .complaint ·)) := by
    simp only [o, Sessions.took, w, hd]
    rw [lst, last, pa, se.1, se.2.1, filter_congr (q := (· ∈ H.spoiledAt X x)) fun j hj => ?_]
    obtain ⟨g, hg, tg, sr⟩ := ft.sources j hj
    obtain ⟨cn, sp⟩ := source_at (X := X) ft kn ok hx hg tg sr
    rw [sp, said_eq fc kn hg tg cn, ← hτ j hj g hg tg _ (entry_short ok hg tg ..), decide_eq_false_iff_not, Ne, List.ofFn_inj]
  clear_value o
  unfold Here.testAt
  rw [hx]
  dsimp only
  by_cases u : ∃ y ∈ x.listed H.l.party, y.2 ≠ H.entryAt X H.l.last y.1
  · rw [if_pos u]
    obtain ⟨⟨g, y⟩, hy, ne⟩ := u
    obtain ⟨hg, li, sn⟩ := Refine.Helped.listed_mem ok hx hy
    have nn : g ≠ .nonces := fun e => (lt g hg).1 (by rw [e])
    obtain ⟨v, hv⟩ := Refine.Helped.bytes_pack ok hx hg li nn sn
    have ey : y = x.bytes H.l.party := by rw [Cut.bytes, Option.mem_def.1 hy]; rfl
    have en : H.entryAt X H.l.last g = MoulinHelped.pack (g.entry H.l.task H.l.party) (H.l.last.entry H.l.party) := by
      cases g <;> first | rfl | exact absurd rfl nn | cases li
    dsimp only at ne hg li sn hv
    rw [ey, hv, en] at ne
    obtain ⟨l1, l2⟩ := ft.own g hg li sn fun e => ne (by rw [e]; rfl)
    refine ⟨.quiet, eo.trans (congrArg some (if_pos ⟨l1, fun e => ne ?_⟩))⟩
    rw [landing_lst, if_neg l2] at e
    rw [← e, show (H.landingAt X x c).r.list H.l.party = _ from Refine.Helped.list_eq ok hx (l' := H.linkAt X x c) rfl _ _ _ hg li sn, hv,
      Byte.unpack_pack, Byte.pack_cut]
  · rw [if_neg u]
    rw [if_neg fun h => h.2 (bk x c p hx (by simpa using u) h.1)] at eo
    rcases m : ((H.echo.erase H.l.party).filter (· ∈ H.spoiledAt X x)).min with _ | j <;> rw [m] at eo
    · exact ⟨rfl, eo⟩
    · dsimp only
      by_cases z : H.l.task.attempts = 0
      · rw [if_pos z]; exact ⟨_, eo⟩
      · rw [if_neg z]; exact ⟨_, eo⟩

/-! ## The steps against their rounds -/
theorem sent_plain {P : Plan} (n σ) : (P.sentAt t i n σ).spread = false := by cases σ <;> rfl
/-- A step up to the commit point fits its round, and there are 23 of them. -/
theorem early_key {γ : List (Broadcast G)} {s k} (ht : t = .keygen ρ) (hG : G.Ok) (ok : t.Ok) (hi : i ∈ t.parties)
    (e : (t.plan.party t i).after (Packed.heardOf γ) = .send s k) :
    Shaped t i (fun _ => True) (t.rounds.getD γ.length []) s ∧ Lists t i (t.rounds.getD γ.length []) s ∧ γ.length < 23 := by
  obtain ⟨_, a, b, -⟩ := follows_after _ (shapes G t i hG ok (mem_union_left _ hi)).1 e
  have ln : ((List.map (fun x : Got G => x.1) (Packed.heardOf γ)).reverse ++ []).length = γ.length := by simp [Packed.heardOf]
  rw [ln] at a b
  subst ht
  have lt : γ.length < 23 := a
  obtain ⟨σ, st, rfl⟩ := (member_fly rfl).1 ⟨k, e⟩
  refine ⟨b, fun g hg li sn ne => ⟨?_, by rw [sent_plain]; simp⟩, lt⟩
  have deep : ∀ e live, Deep Core.Short ((Task.keygen ρ : MoulinHelped.Task G).plan.program e live) 13 := fun _ _ => deep_making ..
  have at' : (γ.length = 16 ∨ γ.length = 18 ∨ γ.length = 20) ∧ i ∈ (Task.keygen ρ : MoulinHelped.Task G).dealers ∨ γ.length = 21 := by
    generalize γ.length = n at *
    interval_cases n <;> simp only [Task.rounds, checkRounds, tagTestRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_zero,
      List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hg <;> rcases hg with rfl | rfl <;>
      first | (cases li; done) | (simp [Field.entry] at ne; done) | exact .inl ⟨by simp, sn⟩ | exact .inr rfl
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩ <;> try (simp at at'; done)
  simp only [Packed.heardOf, List.map_cons, Plan.stage, Task.receivers, if_true, Plan.engineStage] at st
  simp only [List.length_cons] at at'
  split_ifs at st
  split at st
  · cases st
  · rename_i e'
    have := reach_short (deep _ _) e'
    rw [List.length_map] at this; omega
  · rename_i out seen γ' e'
    have := ByteBlame.Road.reach_deep (deep _ _) e'
    rw [List.length_map] at this
    exact at'.elim (fun a => (check_lists st).1 (by omega) a.2) fun a => (check_lists st).2 (by omega) hi
theorem follows_done {O Q β : Type} {R : Q → Type} {ok call ans fin} {b} : ∀ (γ : List (Got G)) {p : PartySteps G O Q R β} {past live},
    Follows ok call ans fin p past live → p.after γ = .done b → ∃ past', fin past' b
  | [], .done _, _, _, h, e | _ :: _, .done _, _, _, h, e => by cases e; exact ⟨_, h⟩
  | r :: γ, .send .., _, _, h, e => follows_done γ (h.2 r.1 r.2) e
  | [], .send .., _, _, _, e | [], .fail, _, _, _, e | _ :: _, .fail, _, _, _, e | [], .ask .., _, _, _, e | _ :: _, .ask .., _, _, _, e => nomatch e
/-- The points that the steps up to the commit point leave have the lengths that the later lists need. -/
theorem tidy_done {γ : List (Got G)} {κ} (hG : G.Ok) (ok : t.Ok) (hi : i ∈ t.parties) (e : (t.plan.party t i).after γ = .done κ) (o) : Tidy (κ.out i o) :=
  let ⟨_, h⟩ := follows_done γ (shapes G t i hG ok (mem_union_left _ hi)).1 e; h.2.1 o
theorem tidy_keep {κ : PrepResult G} (h : Tidy (κ.out H.l.party H.own)) : Tidy (Refine.Helped.Key.keepAt κ H) := by
  simpa [Tidy, Refine.Helped.Key.keepAt] using h
/-- The step s fits the round that follows n replies. -/
def Fit (t : MoulinHelped.Task G) (i : Party G) (n : ℕ) (s : Outgoing G OutputShares) : Prop := Shaped t i Tidy (t.rounds.getD n []) s ∧ Lists t i (t.rounds.getD n []) s
open Refine.Helped in
/-- The steps past the commit point, but for the lists of the tag test, fit their rounds. -/
theorem late_key (ht : t = .keygen ρ) (hi : i ∈ t.parties) :
    Fit t i 23 { body := fun o => { sum := Key.moving t i o } } ∧ Fit t i 24 (Key.listSent t i (· .seedCoin)) ∧ (∀ A, Fit t i 25 (Key.spreadSent t A)) ∧
      (∀ own g, Fit t i 26 (Key.listSent t i fun o => cat (t.groups 1536, Check.ceilDiv 0 (t.f + 1)) own (Key.moreOf g o))) ∧ Fit t i 31 { echo := t.parties } := by
  subst ht
  refine ⟨⟨shaped_none rfl rfl, fun g hg li => ?_⟩, ⟨shaped_list (s := _) (step := .other) rfl (olds_set _) fun o u _ => ?_, fun _ _ _ _ _ => ⟨decide_eq_true hi, by simp [Key.listSent]⟩⟩,
    fun A => ⟨shaped_spread rfl (olds_set (.keygen ρ)) rfl fun o j => ?_, fun g hg li => ?_⟩,
    fun own w => ⟨shaped_list (s := _) (step := .other) rfl (olds_set _) fun o _ _ => ?_, fun _ _ _ _ _ => ⟨decide_eq_true hi, by simp [Key.listSent]⟩⟩,
    shaped_empty rfl (olds_set (.keygen ρ)) rfl fun _ => rfl, fun g hg _ _ ne => ?_⟩
  · obtain rfl := List.mem_singleton.1 hg; cases li
  · exact (van_of_cut u).mono (by simp [Form.span, span]) (Nat.zero_le _)
  · show Van _ (if j ∈ _ then _ else 0)
    split_ifs
    exacts [(van_symbols _ (1536, 0) _ _).mono (by simp [Form.span, span, Task.groups]) (by simp [Form.span, span, per_zero]), van_zero _]
  · obtain rfl := List.mem_singleton.1 hg; cases li
  · exact (van_cat (van_cat (van_cut _ _))).mono (by simp [Form.span, span, Task.groups]) (by simp [Form.span, span, per_zero])
  · obtain rfl := List.mem_singleton.1 hg; simp [Field.entry] at ne
/-- The lists of the tag test fit their rounds, under each step. -/
theorem test_key (ht : t = .keygen ρ) (hi : i ∈ t.parties) {k} (hk : 1 ≤ k ∧ k ≤ 4) (of n x s z st) :
    Fit t i (26 + k) { Refine.Helped.Tags.listAt t i of n x s 0 k z with step := st } := by
  subst ht
  have hf : (Task.keygen ρ : MoulinHelped.Task G).rounds.getD (26 + k) [] = [.echo (Refine.Helped.Tags.nameOf k) (Task.keygen ρ : MoulinHelped.Task G).partyList
      (Task.keygen ρ : MoulinHelped.Task G).partyList (Refine.Helped.Tags.formOf (Refine.Helped.Tags.countOf (Task.keygen ρ : MoulinHelped.Task G) k))] := by
    obtain ⟨a, b⟩ := hk
    interval_cases k <;> rfl
  have ti : i ∈ (Task.keygen ρ : MoulinHelped.Task G).testers := hi
  refine ⟨shaped_echo (by rw [hf]; rfl) (olds_set (.keygen ρ)) rfl fun o j _ _ => ⟨rfl, ?_⟩, fun _ _ _ _ _ => ⟨decide_eq_true ti, by simp [Refine.Helped.Tags.listAt]⟩⟩
  show Van _ (if _ then _ else _)
  rw [if_pos ti, ite_self, List.append_nil]
  exact van_of_cut (Refine.Helped.Tags.entry_cut (Refine.Helped.Key.no_more _)).symm

/-! ## The bytes of a message -/
theorem rounding_key (ht : t = .keygen ρ) (e : H.l.task = t) (hn : H.l.n = d) (hz : H.l.attempts = 0) : Rounding t d H :=
  rounding_early e hn hz (.inl (by rw [ht]; rfl))
section
variable {O Q β : Type} {R : Q → Type} {u : MoulinHelped.Run G O O Q R β} {lock} {F : Fixed G V} {a : Proc G}
theorem facing_key (hz : H.l.attempts = 0) (l : F.Last u H lock) (t : u.transcript.task = H.l.task) (n : u.transcript.past.length = H.l.n)
    (q : ∀ r ∈ u.transcript.past, r.request.1 = []) : Facing (faceAt u) H := by
  obtain ⟨-, s, v, e, h₁, h₂, h₃, -, p, -⟩ := l
  have : faceAt u = ⟨u.transcript.task, u.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by unfold faceAt; rw [e]; rfl
  rw [this]; exact facing_batch q t n hz p h₁ h₂ h₃
/-- The message that the run u has sent in the state H of the process a. -/
theorem bytes_key (ht : a.t = .keygen ρ) (so : Sound a.t) (tk : H.l.task = a.t) (hz : H.l.attempts = 0) (pa : H.l.party = F.i) (hi : F.In F.i)
    (home : ∀ j ∈ a.t.parties, F.In j) (keys : ∀ j ∈ a.t.parties, j ≠ F.i → H.keys j = List.ofFn (F.key j)) (l : F.Last u H lock)
    (t : u.transcript.task = a.t) (n : u.transcript.past.length = H.l.n) (q : ∀ r ∈ u.transcript.past, r.request.1 = [])
    (hn : H.l.n = a.past.length + 1) (ne : a.past ≠ []) (th : H.l.digest = List.ofFn a.th) (cn : Canon H.l H.l.last) (seeds : Fin 64 → Dig) :
    let m := a.bytes F.i F.D H.l.last seeds (F.tagsFor a.th (faceAt u) (.sent H.l.last))
    m = H.messageAt F.X H.l.last ∧ 48 + m.length ≤ 2 ^ 25 := by
  intro m
  have fc := facing_key hz l (t.trans tk.symm) n q
  obtain ⟨-, -, -, -, -, -, -, -, pk, ft⟩ := l
  have kn := knows_key (tk.trans ht) hz pk
  have new : H.l.task.receivers = ∅ := by rw [tk, ht]; rfl
  have ok : RoundOk H.l := Refine.Helped.roundOk_session (tk ▸ so) hz (.inl new)
  have rd := rounding_key ht tk hn hz
  obtain ⟨e₁, e₂⟩ := code_key (N := F.N) (i := F.i) ht so ne
    ({ H.l.last with seeds := fun _ => none }, fun c => (H.l.last.seeds c).map fun _ => seeds c, F.tagsFor a.th (faceAt u) (.sent H.l.last))
  refine ⟨e₁.trans ((body_seeds ..).trans ?_), e₂⟩
  refine body_message (N := F.N) (τ := fun j e => F.point (.keyed (F.key j) (.echo F.i j a.th e))) ⟨rd.task, pa.symm, rd.fields⟩ fc kn ft ok
    (later_key (tk.trans ht) hz (by omega)) cn (fun v j => ?_) (fun f hf tg j hj y hy => ?_) fun S v => ?_
  · simp only [Fixed.tagsFor]; rw [if_pos (pa ▸ v), pa]; rfl
  · obtain ⟨-, sb, nm⟩ := ok.targets f hf H.l.party
    have jm := tk ▸ Fixed.old_of new (sb hj)
    have ne : j ≠ F.i := fun v => nm (by have w : j = H.l.party := v.trans pa.symm; subst w; exact hj)
    rw [pa]
    exact Fixed.tag_to new pa hi (home j jm) (keys j jm ne) th (kn.short f hf) (by omega)
  · rw [show H.l.fields = _ from if_pos hz] at v
    exact absurd v (no_octets (tk.trans ht) _ S)
/-- The tests of the inner step on a reply that is cut. -/
theorem tests_key {k} {r : Broadcast G} (ht : a.t = .keygen ρ) (so : Sound a.t) (tk : H.l.task = a.t) (hz : H.l.attempts = 0) (pa : H.l.party = F.i) (hi : F.In F.i)
    (home : ∀ j ∈ a.t.parties, F.In j) (keys : ∀ j ∈ a.t.parties, j ≠ F.i → H.keys j = List.ofFn (F.key j)) (l : F.Last u H lock)
    (t : u.transcript.task = a.t) (n : u.transcript.past.length = H.l.n) (q : ∀ r ∈ u.transcript.past, r.request.1 = []) (n0 : H.l.n ≠ 0)
    (th : H.l.digest = List.ofFn a.th) (w : u.wait = some k) (bk : H.ReadsBack F.X) (hx : H.l.cut c p = some x) (hr : r.list = (H.landingAt F.X x c).r.list) :
    let o := Sessions.took u r ((H.linkAt F.X x c).received x) fun j e => F.tests a.th (faceAt u) j e (tagIn x j)
    match H.testAt F.X c p with
    | .ok x' => x' = x ∧ o = some (.inr (k r (H.landingAt F.X x c).lst))
    | .error _ => ∃ z, o = some (.inl z) := by
  have fc := facing_key hz l (t.trans tk.symm) n q
  obtain ⟨pu, s, v, e, h₁, h₂, h₃, -, pk, ft⟩ := l
  have kn := knows_key (tk.trans ht) hz pk
  have new : H.l.task.receivers = ∅ := by rw [tk, ht]; rfl
  have ok : RoundOk H.l := Refine.Helped.roundOk_session (tk ▸ so) hz (.inl new)
  exact took_key (N := F.N) (a := u) (k := k) (s := s) (b := H.l.last) (r := r) (handed := (H.linkAt F.X x c).received x)
    (τ := fun j e => F.point (.keyed (F.key j) (.echo j F.i a.th e))) fc kn ft ok bk (later_key (tk.trans ht) hz n0) w (by rw [e]; rfl) (pu.trans pa.symm) rfl
    ⟨h₁, h₂, h₃⟩ hx (by rw [h₃, landing_lst, hr]) fun j hj f hf tg y hy => by
      obtain ⟨f', m, tg', sr⟩ := ft.sources j hj
      have jm : j ∈ a.t.parties := by
        have : j ∈ f'.senders H.l.task := by
          cases f' <;> first | exact (List.mem_filter.1 sr).1 | cases tg'
        exact tk ▸ Fixed.old_of new ((ok.senders f' m).2 this)
      have ne : j ≠ F.i := pa ▸ ne_of_mem_erase hj
      rw [pa]
      exact Fixed.tag_from new pa hi (home j jm) ne (keys j jm ne) th (kn.short f hf) (by omega)
end
end Refine.MoulinHelpedSealed.Keys
