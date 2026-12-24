import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Proof.LinkHideDefs
import MoulinMajority.Proof.LinkNameRight
import MoulinMajority.Proof.SharpPlan
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Sharp
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinMajority.Linking
open Moulin.Engine (nth)
open MoulinMajority.Linking.Hide (Only)
variable {G : Setup} {β γ : Type} {n m : ℕ} {ok : Prop} {cts : List (Party G × Bytes)}

abbrev LA := Two Cell.Ans Names.Ans
def ctAt (cts : List (Party G × Bytes)) (c : ℕ) : Bytes := (cts[c]?.map (·.2)).getD []
def Good (cts : List (Party G × Bytes)) (c : ℕ) (y : Bytes) : Prop := c < cts.length ∧ ctAt cts c ∈ tails y
theorem ctAt_grow {c : ℕ} (h : c < cts.length) (l) : ctAt (cts ++ l) c = ctAt cts c := by
  rw [ctAt, List.getElem?_append_left h, ctAt]
theorem Good.grow {c y} (h : Good cts c y) (l) : Good (cts ++ l) c y :=
  ⟨h.1.trans_le (by simp), by rw [ctAt_grow h.1]; exact h.2⟩
def opened : (z : Cell ⊕ Names) → Lv (LA z)
  | .inl (.own (κ, c, w, y)) => if κ = 0 then bytesOf (.kem c) >>= fun b => pub (.prf b w y) else own (κ, c, w, y)
  | z => call z
def Sound (cts : List (Party G × Bytes)) : Cell ⊕ Names → Prop
  | .inl (.own (κ, c, w, y)) => κ = 0 → w = label "pair" ∧ Good cts c y
  | .inr (.kem _) => False
  | _ => True
def Other : Cell ⊕ Names → Prop | .inl (.own x) => x.1 ≠ 0 | .inr (.kem _) => False | _ => True
variable (cts) in
structure Pal (ok : Prop) (p q : Lv β) (n : ℕ) : Prop where
  (eq : p = q.via opened) (only : ok → Only (Sound cts) q) (calls : Law.Calls (fun _ => true) q n)
theorem Pal.ret (b : β) : Pal cts ok (pure b) (pure b) n := ⟨rfl, fun _ => trivial, trivial⟩
theorem Pal.mono {p q : Lv β} (h : Pal cts ok p q n) (l : n ≤ m := by decide) : Pal cts ok p q m := ⟨h.eq, h.only, Law.calls_mono h.calls l⟩
theorem Pal.bind {p q : Lv β} {f g : β → Lv γ} (h : Pal cts ok p q n) (u : ∀ b, Pal cts ok (f b) (g b) m) :
    Pal cts ok (p >>= f) (q >>= g) (n + m) :=
  ⟨by rw [h.eq, Hop.via_bind]; exact congrArg _ (funext fun b => (u b).eq), fun o => (h.only o).bind fun b => (u b).only o,
    calls_le h.calls (fun b => (u b).calls) le_rfl⟩
theorem Pal.map {p q : Lv β} (f : β → γ) (h : Pal cts ok p q n) : Pal cts ok (f <$> p) (f <$> q) n := h.bind (m := 0) fun _ => .ret _
theorem Pal.each {f g : Fin m → Lv β} (h : ∀ i, Pal cts ok (f i) (g i) n) : Pal cts ok (Common.each m f) (Common.each m g) (m * n) :=
  ⟨by rw [via_each]; exact congrArg _ (funext fun i => (h i).eq), fun o => .each fun i => (h i).only o, calls_each fun i => (h i).calls⟩
theorem Pal.draw (p : PMF β) : Pal cts ok (sample p) (sample p) n := ⟨rfl, fun _ _ => trivial, fun _ _ => trivial⟩
theorem Other.opened {z} (h : Other z) : Sharp.opened z = call z := by
  rcases z with (_ | ⟨κ, c, w, y⟩ | _ | _) | _ <;> first | rfl | exact if_neg h
theorem Other.sound {z} (h : Other z) : Sound cts z := by
  rcases z with (_ | ⟨κ, c, w, y⟩ | _ | _) | _ | _ | _ <;> first | trivial | exact fun u => (h u).elim
theorem Pal.cell (z : Cell ⊕ Names) (h : Other z) : Pal cts ok (.ask z .ret) (.ask z .ret) 1 :=
  ⟨h.opened.symm.trans (via_call _ z).symm, fun _ => ⟨h.sound, fun _ => trivial⟩, calls_one z⟩
theorem pal_pub (f) : Pal cts ok (pub f) (pub f) 1 := .cell _ trivial
theorem pal_kemAt (e y) (h : ok → ∀ c, e = .inl c → Good cts c y) : Pal cts ok (kemAt 1 e y) (kemAt 2 e y) 1 := by
  rcases e with c | b
  · refine ⟨?_, fun o => ⟨fun _ => ⟨rfl, h o c rfl⟩, fun _ => trivial⟩, calls_one _⟩
    have : opened (.inl (.own (0, c, label "pair", y))) = bytesOf (.kem c) >>= fun b => pub (.prf b (label "pair") y) := by
      rw [opened, if_pos rfl]
    exact ((via_call opened (.inl (.own (0, c, label "pair", y)))).trans this).symm
  · exact pal_pub _
def Edged (s : HiddenStore G) : Prop := ∀ e ∈ s.edges, Good s.cts e.1.1 e.1.2 ∧ ∀ c, e.2.1 = .inl c → Good s.cts c e.2.2
variable (s : HiddenStore G) (h : ok → Edged s)
include h
theorem pal_pairKey (c) : Pal s.cts ok (pairKey 1 s c) (pairKey 2 s c) 2 := by
  unfold pairKey; rw [if_pos (by decide), if_pos (by decide)]
  cases e : s.edges.find? (·.1.1 = c) with
  | none => exact .ret _
  | some x =>
    have m := List.mem_of_find?_eq_some e
    have u : x.1.1 = c := by simpa using List.find?_some e
    exact (pal_kemAt _ _ fun o _ v => Sum.inl.inj v ▸ u ▸ (h o x m).1).bind (m := 1) fun _ =>
      (pal_kemAt _ _ fun o => (h o x m).2).bind (m := 0) fun _ => .ret _
theorem pal_pairAt (e w y) : Pal s.cts ok (pairAt 1 s e w y) (pairAt 2 s e w y) 3 := by
  rcases e with c | b
  exacts [(pal_pairKey s h c).bind (m := 1) fun b => pal_pub (.prf b (label w) y), (pal_pub _).mono]
theorem pal_named (e : ℕ ⊕ Bytes) : Pal s.cts ok (e.elim (nameOf 1 s) pure) (e.elim (nameOf 2 s) pure) 3 := by
  rcases e with c | b
  · simp only [Sum.elim_inl]; unfold nameOf
    cases s.made.find? (·.2 = c) with
    | none => exact ((Pal.cell (.inr (.name c)) trivial).map _).mono
    | some x => exact (pal_pairAt s h _ _ _).map _
  · exact .ret _
theorem pal_gAt (e w y) : Pal s.cts ok (gAt 1 s e w y) (gAt 2 s e w y) 4 :=
  (pal_named s h e).bind (m := 1) fun b => pal_pub (.g (label w) (encode (b :: y)))
omit h
theorem ask_cell (f : Fun) : ∃ (z : Cell) (m : z.Ans → f.Ans), Other (.inl z) ∧ s.ask f = m <$> call z := by
  cases f with
  | g w y =>
    simp only [HiddenStore.ask, HiddenStore.own]
    split
    · split
      exacts [⟨.own (2, _), _, (show (2 : Fin 3) ≠ 0 by decide), rfl⟩, ⟨.dither .., _, trivial, rfl⟩, ⟨.own (2, _), id, (show (2 : Fin 3) ≠ 0 by decide), rfl⟩]
    · exact ⟨.pub (.g w y), id, trivial, rfl⟩
  | hash y => exact ⟨.pub (.hash y), id, trivial, rfl⟩
  | prf a b c => exact ⟨.pub (.prf a b c), id, trivial, rfl⟩
variable (k : Kit G)
theorem level_ask (L) {f : Fun} {z : Cell} {m : z.Ans → f.Ans} (e : s.ask f = m <$> call z) :
    level k L s (.ask f) = (·, s) <$> m <$> .ask (.inl z) .ret := by
  show cells ((·, s) <$> s.ask f) = _; rw [e]; rfl
theorem good_dec {h ct y c} (e : s.dec k h ct = .inl c) (t : ct ∈ tails y) : Good s.cts c y := by
  unfold HiddenStore.dec at e
  cases f : s.cts.idxOf? (h, ct) <;> rw [f] at e <;> cases e
  obtain ⟨a, b, -⟩ := List.idxOf?_eq_some_iff.1 f
  exact ⟨a, by rw [ctAt, List.getElem?_eq_getElem a, b]; exact t⟩
theorem pal_level (l) (x : SecretCall G) : Pal s.cts (Edged s ∧ Sec.fair l x) (level k 1 s x) (level k 2 s x) 32 := by
  have q : Edged s ∧ Sec.fair l x → Edged s := And.left
  cases x with
  | ask f =>
    obtain ⟨z, m, a, e⟩ := ask_cell s f
    rw [level_ask s k 1 e, level_ask s k 2 e]; exact (((Pal.cell _ a).map _).map _).mono
  | hash y => exact ((pal_pub _).map _).mono
  | hedge | source | seed => exact .ret _
  | nonce => simp only [Name.right_nonce]; exact ((Pal.draw _).map _).map _
  | enc h =>
    cases h
    · simp only [Name.right_enc_host]; split_ifs
      exacts [(Pal.draw _).map _, .ret _]
    · simp only [Name.right_enc_key]; exact (Pal.draw _).map _
  | pair h ct n x y =>
    cases e : s.kems.getD n (.inr [])
    · simp only [Name.right_pair k _ e]; exact .ret _
    · simp only [Name.right_pair_raw k _ e]
      exact ((pal_kemAt _ _ fun _ _ v => (Sum.inr_ne_inl v).elim).bind fun _ => (pal_kemAt _ _ fun o _ v => good_dec s k v o.2.1).map _).mono
  | outside => exact ((pal_kemAt _ _ fun o _ v => good_dec s k v o.2).map _).mono
  | run n y =>
    cases e : s.pairs.getD n (.inr [])
    · simp only [Name.right_run k _ e]; exact .ret _
    · simp only [Name.right_run_raw k _ e]; exact ((pal_pub _).map _).mono
  | tag n y => exact ((pal_pairAt s q _ _ _).map _).mono
  | check n y => exact ((pal_pairAt s q _ _ _).map _).mono
  | onlinePad n y => exact ((pal_pairAt s q _ _ _).map _).mono
  | commitHash => exact ((pal_gAt s q _ _ _).map _).mono
  | draws n x =>
    simp only [level]; cases x.input
    exacts [.ret _, ((pal_gAt s q _ _ _).map _).mono]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [level]; cases x.input
      exacts [.ret _, ((pal_gAt s q _ _ _).map _).mono]
    · exact ((pal_pairAt s q _ _ _).map _).mono
  | dither => exact ((Pal.each fun _ => pal_gAt s q _ _ _).map _).mono
  | wideMask =>
    rw [Name.right_wide k s (L := 1) (by decide), Name.right_wide k s (L := 2) (by decide)]
    exact (((Pal.draw (n := 0) _).map _).bind (m := 4 * 1) fun key =>
      (Pal.each fun j => pal_pub (.g _ (encode [key, text "wide", le 2 j]))).map _).mono (m := 32)
  | disclose => exact ((pal_named s q _).map _).mono
def Held (l : List (Bytes × ℕ)) (s : HiddenStore G) : Prop := Edged s ∧
  ∀ p ∈ l, p.2 < s.kems.length ∧ ∀ a, s.kems.getD p.2 (.inr []) = .inl a → a < s.cts.length ∧ ctAt s.cts a = p.1
theorem held_level (sized : ∀ y m, (k.K.enc y m).1.length = 1568) (l) (x : SecretCall G) :
    Leaves (fun r => s.cts <+: r.2.cts ∧ Sec.sized x r.1 ∧ (Held l s → Sec.fair l x → Held (Sec.got l x r.1) r.2)) (level k 2 s x) := by
  have same : s.cts <+: s.cts ∧ True ∧ (Held l s → True → Held l s) := ⟨List.prefix_rfl, trivial, fun h _ => h⟩
  have old {e} {p : Bytes × ℕ} (u : p.2 < s.kems.length) : (s.kems ++ [e]).getD p.2 (.inr []) = s.kems.getD p.2 (.inr []) :=
    List.getD_append _ _ _ _ u
  have new (e) : (s.kems ++ [e]).getD s.kems.length (.inr []) = e := by simp
  cases x with
  | ask f => show Leaves _ (Linking.cells ((·, s) <$> s.ask f)); rw [Linking.cells, Hop.via_map]; exact leaves_map _ fun _ => same
  | nonce => rw [Name.right_nonce]; exact leaves_map _ fun _ => same
  | hash | tag | check | onlinePad | commitHash | dither | disclose => exact leaves_map _ fun _ => same
  | outside => exact leaves_map _ fun _ => ⟨List.prefix_rfl, trivial, fun h _ => h⟩
  | hedge | source | seed => exact same
  | enc e =>
    cases e
    · rw [Name.right_enc_host]; split_ifs
      · refine leaves_map _ fun _ => ⟨List.prefix_append .., by rintro _ ⟨⟩; exact sized .., fun h _ =>
          ⟨fun e m => ⟨(h.1 e m).1.grow _, fun c v => ((h.1 e m).2 c v).grow _⟩, fun p m => ?_⟩⟩
        simp only [List.length_append, List.length_singleton]
        rcases List.mem_cons.1 m with rfl | m
        · refine ⟨Nat.lt_succ_self _, fun a v => ?_⟩
          obtain rfl := Sum.inl.inj ((new _).symm.trans v)
          exact ⟨Nat.lt_succ_self _, by simp [ctAt]⟩
        · obtain ⟨a, b⟩ := h.2 p m
          refine ⟨a.trans (Nat.lt_succ_self _), fun c v => ?_⟩
          obtain ⟨u, w⟩ := b c ((old a).symm.trans v)
          exact ⟨u.trans (Nat.lt_succ_self _), (ctAt_grow u _).trans w⟩
      · exact ⟨List.prefix_rfl, nofun, fun h _ => h⟩
    · rw [Name.right_enc_key]
      refine leaves_map _ fun _ => ⟨List.prefix_rfl, by rintro _ ⟨⟩; exact sized .., fun h _ => ⟨h.1, fun p m => ?_⟩⟩
      simp only [List.length_append, List.length_singleton]
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨Nat.lt_succ_self _, fun a v => nomatch (new _).symm.trans v⟩
      · exact ⟨(h.2 p m).1.trans (Nat.lt_succ_self _), fun c v => (h.2 p m).2 c ((old (h.2 p m).1).symm.trans v)⟩
  | pair e ct n x y =>
    cases u : s.kems.getD n (.inr [])
    · rw [Name.right_pair k _ u, Name.joined]; split_ifs
      · exact ⟨List.prefix_rfl, trivial, fun h _ => h⟩
      · refine ⟨List.prefix_rfl, trivial, fun h f => ⟨fun d m => (List.mem_append.1 m).elim (h.1 d) fun m => ?_, h.2⟩⟩
        obtain rfl := List.mem_singleton.1 m
        obtain ⟨t, c, a, b⟩ := f
        obtain ⟨v, w⟩ := (h.2 _ a).2 _ u
        exact ⟨⟨v, w ▸ b⟩, fun _ v => good_dec s k v t⟩
    · rw [Name.right_pair_raw k _ u]
      exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨List.prefix_rfl, trivial, fun h _ => h⟩
  | run n y =>
    cases u : s.pairs.getD n (.inr [])
    · rw [Name.right_run k _ u]; exact same
    · rw [Name.right_run_raw k _ u]; exact leaves_map _ fun _ => same
  | draws n x =>
    simp only [level]; cases x.input
    exacts [same, leaves_map _ fun _ => same]
  | refused n x =>
    rcases x with x | ⟨y, b⟩
    · simp only [level]; cases x.input
      exacts [same, leaves_map _ fun _ => same]
    · exact leaves_map _ fun _ => same
  | wideMask => exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => same
end MoulinMajority.Sharp
