import Common.Hops.Proof.HiddenBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkNameRel
/-! # The calls that add a secret -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Name
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {s : Safe G} {ρ : Ring G} {t : HiddenStore G} {tr : List (ℕ × Bytes)}

def Post (k : Kit G) (t₀ : HiddenStore G) (g : Log) (x : SecretCall G) (b : x.Reply × Safe G × Ring G) (T : TL) (b' : x.Reply × HiddenStore G) (T' : TR) : Prop :=
  b.1 = b'.1 ∧ Sym b.2.1 b.2.2 b'.2 (g.note k t₀ x b'.1).tried ∧ Tabs b.2.1 b.2.2 b'.2 T T' ∨ ¬ Apart0 b.2.2 ∨ (g.note k t₀ x b'.1).bad = true
theorem snoc {α γ : Type} {Rl : α → γ → Prop} {l l'} (h : List.Forall₂ Rl l l') {a c} (d : Rl a c) : List.Forall₂ Rl (l ++ [a]) (l' ++ [c]) :=
  List.rel_append h (.cons d .nil)
theorem last_rel {α γ : Type} {Rl : α → γ → Prop} {l : List α} {y l'} (h : List.Forall₂ Rl (l ++ [y]) l') :
    ∃ a y', l' = a ++ [y'] ∧ List.Forall₂ Rl l a ∧ Rl y y' := by
  induction l generalizing l' with
  | nil => cases h with | cons r n => cases n; exact ⟨[], _, rfl, .nil, r⟩
  | cons b l ih => cases h with | cons r n => obtain ⟨a, y', rfl, ra, ry⟩ := ih n; exact ⟨_ :: a, y', rfl, .cons r ra, ry⟩
theorem swapL {β : Type} (z z' : PairPoint) (f : Stream → Stream → β) (T : TL) (F : β × TL → ℝ≥0∞) :
    avg (lazyT νL (cellL z >>= fun u => f u <$> cellL z') T) F = avg (lazyT νL (cellL z' >>= fun v => (f · v) <$> cellL z) T) F := by
  show avg (lazyT νL (.ask (.inr z) fun u => .ask (.inr z') fun v => .ret (f u v)) T) F =
    avg (lazyT νL (.ask (.inr z') fun v => .ask (.inr z) fun u => .ret (f u v)) T) F
  by_cases e : z = z'
  · subst e
    cases a : T (.inr z) with
    | some u => simp only [lazyT_ask_some _ a]
    | none => rw [avg_lazy_none _ a, avg_lazy_none _ a]; simp only [lazyT_ask_some _ (put_self T (.inr z) _)]
  have n : (Sum.inr z : (Fun ⊕ ℕ × Bytes) ⊕ PairPoint) ≠ .inr z' := by simpa using e
  cases a : T (.inr z) with
  | some u =>
    cases b : T (.inr z') with
    | some v => simp only [lazyT_ask_some _ a, lazyT_ask_some _ b]
    | none =>
      rw [lazyT_ask_some _ a, avg_lazy_none _ b, avg_lazy_none _ b]
      exact congrArg _ (funext fun v => by rw [lazyT_ask_some _ ((put_ne T v n).trans a)])
  | none =>
    cases b : T (.inr z') with
    | some v =>
      rw [lazyT_ask_some _ b, avg_lazy_none _ a, avg_lazy_none _ a]
      exact congrArg _ (funext fun u => by rw [lazyT_ask_some _ ((put_ne T u n.symm).trans b)])
    | none =>
      rw [avg_lazy_none _ a, avg_lazy_none _ b]
      have l (u) := avg_lazy_none (ν := νL) (fun v => .ret (f u v)) ((put_ne T u n.symm).trans b) F
      have r (v) := avg_lazy_none (ν := νL) (fun u => .ret (f u v)) ((put_ne T v n).trans a) F
      simp only [l, r]; rw [Common.Hop.Key.avg_comm]
      refine congrArg _ (funext fun v => congrArg _ (funext fun u => ?_))
      have : put (put T (.inr z) u) (.inr z') v = put (put T (.inr z') v) (.inr z) u := by unfold put; convert update_comm n (some u) (some v) T
      rw [this]
theorem add_concat (l : List (Source G)) (y x) : add (l ++ [y]) x = l ++ [{ y with items := y.items ++ [x] }] := by
  unfold add
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih
theorem add_coin {l : List (Source G)} {n : ℕ} {y : Source G} (m : y ∈ l[n]?) (x) : ∃ y' ∈ (add l x)[n]?, y'.coin = y.coin := by
  unfold add; rw [List.getElem?_modify, Option.mem_def.1 m]; split_ifs <;> simp
theorem roomed_last {hedge owner pos n} {l : List (Source G)} (z : 0 < n) (last : pos < 2 ^ 25 → ∃ y ∈ l.getLast?, y.owner = owner) :
    ∃ l₀ y, (roomed hedge owner pos l n).2.2 = l₀ ++ [y] ∧ y.owner = owner := by
  unfold roomed; split_ifs with c
  · exact ⟨l, _, rfl, rfl⟩
  · obtain ⟨y, m, e⟩ := last (by omega); exact ⟨l.dropLast, y, (List.dropLast_append_getLast? y m).symm, e⟩
theorem roomed_get {hedge owner pos n} {a : ℕ} {y : Source G} {l : List (Source G)} (m : y ∈ l[a]?) : y ∈ (roomed hedge owner pos l n).2.2[a]? := by
  unfold roomed; split_ifs
  · rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1]; exact m
  · exact m
theorem roomed_eq (hedge owner pos n) (l l' : List (Source G)) : (roomed hedge owner pos l n).1 = (roomed hedge owner pos l' n).1 ∧
    (roomed hedge owner pos l n).2.1 = (roomed hedge owner pos l' n).2.1 := by unfold roomed; split_ifs <;> exact ⟨rfl, rfl⟩
theorem Sym.note (h : Sym s ρ t tr) {n} (z : 0 < n) (x e) : Sym (notedL s n x) ρ (t.note n e) tr := by
  rw [note_eq, notedL_eq, h.hedge, h.owner, h.pos]
  obtain ⟨l₀, y, el, eo⟩ := roomed_last (hedge := s.hedge) z h.last
  refine { h with hedge := (roomed_eq ..).1, owner := rfl, pos := congrArg (· + n) (roomed_eq ..).2, once := ⟨h.once.1, fun a m => ?_⟩, last := fun _ => ?_ }
  · obtain ⟨y, my, c⟩ := h.once.2 a m
    obtain ⟨y', my', c'⟩ := add_coin (roomed_get (hedge := s.hedge) (owner := s.owner) (pos := s.pos) (n := n) my) x
    exact ⟨y', my', c' ▸ c⟩
  · dsimp only; rw [el, add_concat]; exact ⟨_, List.getLast?_concat .., eo⟩
theorem Tabs.note (h : Sym s ρ t tr) {T T'} (u : Tabs s ρ t T T') {n} (z : 0 < n) {x e}
    (v : ItemVal ρ.made s.owner t.names.length (nameAt t) T' x e) : Tabs (notedL s n x) ρ (t.note n e) T T' := by
  rw [note_eq, notedL_eq, h.hedge, h.owner, h.pos]
  refine ⟨u.same, u.nameNone, { u.know with sources := ?_ }⟩
  obtain ⟨l₀, y, el, eo⟩ := roomed_last (hedge := s.hedge) z h.last
  have r : List.Forall₂ (SrcRel ρ.made t.names.length (nameAt t) T') (roomed s.hedge s.owner s.pos s.sources n).2.2
      (roomed s.hedge s.owner s.pos t.sources n).2.2 := by
    unfold roomed; split_ifs; exacts [snoc u.know.sources ⟨rfl, rfl, rfl, .nil⟩, u.know.sources]
  dsimp only
  generalize (roomed s.hedge s.owner s.pos t.sources n).2.2 = l' at r ⊢
  rw [el] at r ⊢
  obtain ⟨a, y', rfl, ra, ry⟩ := last_rel r
  rw [add_concat, add_concat]
  exact snoc ra ⟨ry.1, ry.2.1, ry.2.2.1, snoc ry.2.2.2 (eo ▸ v)⟩
variable {g : Log} (h : Sym s ρ t g.tried) {T : TL} {T' : TR} (u : Tabs s ρ t T T')
include h u
theorem step_seed {F F'} (x : Extra νR F') (w : ∀ b T b' T', Post k t g .seed b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k .seed (s, ρ)) T) F ≤ avg (lazyT νR (level k 2 t .seed) T') F' := by
  have e := u.nameNone _ le_rfl
  rw [left_seed, right_seed, avg_lazy_pure, ← x.2 _ (bytesOf (.name t.names.length)), avg_lazy_draw, bytesOf, avg_lazy_none _ e]
  refine avg_le_avg fun v _ => ?_
  dsimp only
  rw [avg_lazy_pure, lazyT_ret, avg_pure]; dsimp only
  have xt := put_ext e v
  let s₁ : Safe G := { s with names := s.names ++ [List.ofFn v], namesOf := s.namesOf ++ [s.owner] }
  let t₁ : HiddenStore G := { t with names := t.names ++ [.inl t.names.length], namesOf := t.namesOf ++ [t.owner] }
  have new : NameVal t₁.names.length (nameAt t₁) (put T' (.inr (.name t.names.length)) v) (List.ofFn v) (.inl t.names.length) := by
    have : t.made.find? (·.2 = t.names.length) = none := List.find?_eq_none.2 fun y m => by simpa using (h.made y m).2.1.ne
    refine ⟨by simp [t₁], ?_⟩
    show Known νR (nm _ t.made _) _ _
    unfold nm; simp only [this]; exact Known.ask (put_self ..) _
  have h₁ : Sym s₁ ρ t₁ g.tried := { h with
    namesOf := by simp only [s₁, t₁, h.namesOf, h.owner]
    made := fun y m => ⟨(h.made y m).1, by have := (h.made y m).2.1; simp [t₁]; omega, (h.made y m).2.2⟩ }
  have kn := u.know.mono xt
  have u₁ : Tabs s₁ ρ t₁ T (put T' (.inr (.name t.names.length)) v) := by
    refine ⟨⟨fun f n => ?_, fun a y => ?_, fun a y => ?_, fun a y => ?_⟩, fun c l => ?_, { kn with
      names := snoc (kn.names.imp fun _ _ r => r.move (by simp [t₁]) fun _ _ _ r => r) new
      sources := kn.sources.imp fun _ _ r => r.move (List.prefix_refl _) (by simp [t₁]) fun _ _ _ r => r }⟩
    · rw [put_ne _ _ (by simp), u.same.pub f n]
    · rw [put_ne _ _ (by simp), u.same.src]
    · rw [put_ne _ _ (by simp), u.same.key]
    · rw [put_ne _ _ (by simp), u.same.cap]
    · simp only [t₁, List.length_append, List.length_singleton] at l
      rw [put_ne _ _ (by simp; omega), u.nameNone c (by omega)]
  have es : (let s' := notedL s 64 (.inr (List.ofFn v)); ({ s' with names := s'.names ++ [List.ofFn v], namesOf := s'.namesOf ++ [s'.owner] } : Safe G)) =
      notedL s₁ 64 (.inr (List.ofFn v)) := by rw [notedL_eq, notedL_eq]
  dsimp only at es
  rw [es]
  exact w _ _ _ _ (.inl ⟨by rw [notedL_eq]; exact u.know.names.length_eq, h₁.note (by decide) .., u₁.note h₁ (by decide) new⟩)
theorem step_enc_key (key) {F F'} (w : ∀ b T b' T', Post k t g (.enc (.inr key)) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k (.enc (.inr key)) (s, ρ)) T) F ≤ avg (lazyT νR (level k 2 t (.enc (.inr key))) T') F' := by
  rw [left_enc_key, right_enc_key]
  refine ((Twins.sample _).maps fun m T T' u => ?_) T T' F F' u w
  let b : Bytes := List.ofFn (k.K.enc key m).2
  let s₁ : Safe G := { s with kems := s.kems ++ [.inr b] }
  have h₁ : Sym s₁ ρ { t with kems := t.kems ++ [.inr b] } g.tried := { h with kems := by simp only [s₁, h.kems] }
  have es : ({ notedL s 32 (.inr (List.ofFn m)) with kems := (notedL s 32 (.inr (List.ofFn m))).kems ++ [.inr b] } : Safe G) =
      notedL s₁ 32 (.inr (List.ofFn m)) := by rw [notedL_eq, notedL_eq]
  dsimp only; rw [es]
  exact .inl ⟨by rw [notedL_eq, h.kems], h₁.note (by decide) .., Tabs.note h₁ ⟨u.same, u.nameNone, { u.know with }⟩ (by decide) rfl⟩
omit u in
theorem may_iff (a i) : t.May k a i ↔ ρ.May k a i := by
  unfold HiddenStore.May Ring.May; rw [h.down, h.caps, h.cts, List.zip_map', List.countP_map]; rfl
theorem step_enc (i) {F F'} (w : ∀ b T b' T', Post k t g (.enc (.inl i)) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k (.enc (.inl i)) (s, ρ)) T) F ≤ avg (lazyT νR (level k 2 t (.enc (.inl i))) T') F' := by
  cases eo : s.owner with
  | none => rw [left_enc_none k s ρ i eo, right_enc_none k i (h.owner.trans eo), avg_lazy_pure, avg_lazy_pure]; exact w _ _ _ _ (.inl ⟨rfl, h, u⟩)
  | some a =>
  rw [left_enc_host k s ρ i eo, right_enc_host k i (h.owner.trans eo)]
  refine ((Twins.sample _).maps fun m T T' u => ?_) T T' F F' u w
  have l : t.cts.length = ρ.made.length := by rw [h.cts, List.length_map]
  dsimp only; rw [h.seeds, l]
  by_cases c : ρ.May k a i
  swap
  · rw [if_neg c, if_neg (mt (may_iff h a i).1 c)]
    exact .inl ⟨rfl, h.note (by decide) .., u.note h (by decide) rfl⟩
  rw [if_pos c, if_pos ((may_iff h a i).2 c)]
  generalize k.K.enc (k.K.gen (ρ.seeds i)).1 m = y
  let ρ₁ : Ring G := { ρ with made := ρ.made ++ [⟨a, i, y.1, List.ofFn y.2, List.ofFn m⟩] }
  by_cases n : Apart0 ρ₁
  swap
  · exact .inr (.inl n)
  let s₁ : Safe G := { s with kems := s.kems ++ [.inl ρ.made.length] }
  let t₁ : HiddenStore G := { t with seeds := ρ.seeds, kems := t.kems ++ [.inl ρ.made.length], cts := t.cts ++ [(i, y.1)], caps := t.caps ++ [(a, List.ofFn y.2)] }
  have h₁ : Sym s₁ ρ₁ t₁ g.tried := { h with
    seeds := rfl
    cts := by simp [t₁, ρ₁, h.cts], caps := by simp [t₁, ρ₁, h.caps], apart := n, kems := by simp only [s₁, t₁, h.kems]
    owned := fun x mx c e => by
      obtain ⟨z, mz, r⟩ := h.owned x mx c e
      exact ⟨z, by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 mz).1]; exact mz, r⟩ }
  have u₁ : Tabs s₁ ρ₁ t₁ T T' := ⟨u.same, u.nameNone, { u.know with
    sources := u.know.sources.imp fun _ _ r => r.move (List.prefix_append ..) le_rfl fun _ _ _ r => r }⟩
  have es : ({ notedL s 32 (.inl ρ.made.length) with kems := (notedL s 32 (.inl ρ.made.length)).kems ++ [.inl ρ.made.length] } : Safe G) =
      notedL s₁ 32 (.inl ρ.made.length) := by rw [notedL_eq, notedL_eq]
  rw [es]
  exact .inl ⟨by rw [notedL_eq, h.kems], h₁.note (by decide) .., u₁.note h₁ (by decide) ⟨_, List.getElem?_concat_length, eo, rfl⟩⟩
omit u in
theorem Sym.try (i ct) : Sym s (tryR k ρ i ct) t (if (t.dec k i ct).isRight then g.tried ++ [(i.val, ct)] else g.tried) := by
  refine { h with tried := ?_, apart := ⟨h.apart.1, fun c m w => ?_⟩ }
  · rw [dec_eq h, h.tried]; simp only [tryR]; split_ifs <;> simp
  · simp only [tryR] at w; split_ifs at w with r
    · rcases List.mem_append.1 w with w | w
      · exact h.apart.2 c m w
      · unfold dec0 at r
        cases e : ρ.made.findIdx? fun c => decide (c.host = i ∧ c.ct = ct) with
        | none => have := List.findIdx?_eq_none_iff.1 e c m; simp only [List.mem_singleton, Prod.mk.injEq] at w; simp [w.1, w.2] at this
        | some _ => rw [e] at r; cases r
    · exact h.apart.2 c m w
omit u in
theorem fine : g.Fine t := by
  refine ⟨h.cts ▸ .of_map (·.2) (by simpa [List.map_map, comp_def] using h.apart.1), fun x m w => ?_⟩
  rw [h.cts] at m; obtain ⟨c, mc, rfl⟩ := List.mem_map.1 m
  rw [h.tried] at w; obtain ⟨z, mz, e⟩ := List.mem_map.1 w
  simp only [Prod.mk.injEq] at e
  exact h.apart.2 c mc (by rwa [← Fin.ext e.1, ← e.2])
omit u in
theorem dec_host {i ct c} (e : t.dec k i ct = .inl c) : ∃ y ∈ ρ.made[c]?, y.host = i := by
  rw [dec_eq h] at e; unfold dec0 at e
  cases f : ρ.made.findIdx? fun c => decide (c.host = i ∧ c.ct = ct) with
  | none => rw [f] at e; cases e
  | some a =>
    rw [f] at e; cases e
    obtain ⟨l, p, -⟩ := List.findIdx?_eq_some_iff_getElem.1 f
    exact ⟨_, List.getElem?_eq_getElem l, by simpa using (by simpa using p : _ ∧ _).1⟩
omit u in
theorem owned_snoc {e : ℕ ⊕ Bytes} {i : Party G} (new : ∀ c, e = .inl c → ∃ y ∈ ρ.made[c]?, some i = some y.sender ∨ some i = some y.host) :
    ∀ x ∈ (t.pairs ++ [e]).zip (t.pairsOf ++ [some i]), ∀ c, x.1 = .inl c → ∃ y ∈ ρ.made[c]?, x.2 = some y.sender ∨ x.2 = some y.host := by
  rw [List.zip_append h.len]; intro x m
  rcases List.mem_append.1 m with m | m
  exacts [h.owned x m, by obtain rfl := List.mem_singleton.1 m; exact new]
theorem step_pair (i ct n x y) {F F'} (xt : Extra νR F') (w : ∀ b T b' T', Post k t g (.pair i ct n x y) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k (.pair i ct n x y) (s, ρ)) T) F ≤ avg (lazyT νR (level k 2 t (.pair i ct n x y)) T') F' := by
  have ht := h.try (k := k) i ct
  have po : t.pairsOf ++ [some i] = s.pairsOf ++ [some i] := by rw [h.pairsOf]
  have pl (e) : (t.pairs ++ [e]).length = (t.pairsOf ++ [some i]).length := by simp [h.len]
  rw [left_pair, ← dec_eq h, show s.kems.getD n (.inr []) = t.kems.getD n (.inr []) by rw [h.kems]]
  cases e : t.hiddenKem n with
  | none =>
    rw [right_pair_raw k e, kemAt_eq h, kemAt_eq h]
    refine ((readT _).bind fun a => (readT _).maps fun v T T' u => .inl ⟨u.know.pairs.length_eq, ?_, u.same, u.nameNone,
      { u.know with pairs := snoc u.know.pairs rfl }⟩) T T' F F' u w
    rw [pair_tried]; exact { ht with pairsOf := po, len := pl _, owned := owned_snoc h nofun }
  | some a =>
    obtain ⟨ea, na⟩ : t.kems.getD n (.inr []) = .inl a ∧ a ∉ t.shownKems := by
      unfold HiddenStore.hiddenKem at e; rw [Option.filter_eq_some_iff, Sum.getLeft?_eq_some_iff] at e; simpa using e
    have pa : kemPt ρ (.inl a) (encode x) = (.inr a, encode x) := if_pos ⟨rfl, h.shownK ▸ na⟩
    rw [ea, pa]
    by_cases m : Mutual t a (t.dec k i ct) x y
    · rw [right_pair_mutual k e m]
      obtain ⟨c, eb, nc, m⟩ := m
      have pc : kemPt ρ (.inl c) (encode y) = (.inr c, encode y) := if_pos ⟨rfl, h.shownK ▸ nc⟩
      rw [eb, pc]
      refine touch ((readT _).two (readT _) (noDraw_readR _) (noDraw_readR _) _) u xt _ ?_
      rintro _ T _ T' ⟨v, v', rfl, u, kn, kn'⟩
      refine w _ _ _ _ (.inl ⟨u.know.pairs.length_eq, ?_, u.same, u.nameNone, { u.know with pairs := snoc u.know.pairs ⟨List.mem_map.2 ⟨_, m, rfl⟩, ?_⟩ }⟩)
      · rw [pair_tried]
        obtain ⟨z, mz, ez⟩ := dec_host h eb
        exact { ht with pairsOf := po, len := pl _, owned := owned_snoc h fun c' q => ⟨z, Sum.inl.inj q ▸ mz, .inr (ez ▸ rfl)⟩ }
      · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, m, by simp⟩ : (t.edges.find? (·.1.1 = c)).isSome)
        obtain rfl : z = _ := List.inj_on_of_nodup_map h.edges (List.mem_of_find?_eq_some hz) m (by simpa using List.find?_some hz)
        obtain ⟨v₀, k₀, hv⟩ := u.know.half _ m a rfl na
        obtain rfl : v₀ = v := known_one k₀ kn
        have ns : t.shownPairs.lookup c = none := by
          rw [List.lookup_eq_none_iff]; intro p mp; simpa using fun q : c = p.1 => nc ((h.keysShown c).1 (List.mem_map.2 ⟨p, mp, q.symm⟩)).2
        show Known νR (pk _ _ _ c) _ _
        unfold pk; simp only [ns, hz, Option.elim] at hv ⊢; rw [hv, xor64_comm, ← xor64_eq]
        exact kn'.map _
    rw [right_pair_new k e m, kemAt_eq h]
    have bad (r) (c : a ∈ t.edges.map (·.1.1) ∨ ∀ z ∈ t.caps[a]?, z.1 ≠ i) : (g.note k t (.pair i ct n x y) r).bad = true := by
      unfold Log.note Log.try; simp only [e]; rw [if_neg m]
      simp only [fine h, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; tauto
    rw [swapL, avg_lazy_bind, avg_lazy_map]
    refine (readT _).known (noDraw_readR _) T T' _ _ u ?_
    rintro v T _ T' ⟨rfl, u, kn'⟩
    rw [avg_lazy_map, ← avg_lazy_pure (ν := νR) _ T' F']
    refine touch (((readT (.inr a, encode x)).keep (Known νR (readR (kemPt ρ (t.dec k i ct) (encode y))) v) fun _ _ => Known.mono).known
      (noDraw_readR _)) ⟨u, kn'⟩ xt _ ?_
    rintro v' T _ T' ⟨rfl, ⟨u, kn'⟩, kn⟩
    by_cases c : a ∈ t.edges.map (·.1.1) ∨ ∀ z ∈ t.caps[a]?, z.1 ≠ i
    · exact w _ _ _ _ (.inr (.inr (bad _ c)))
    obtain ⟨c, c'⟩ := not_or.1 c
    have old (c) (m : c ∈ t.edges.map (·.1.1)) := pk_edge (sp := t.shownPairs) m (h.halves ▸ m) ((a, encode x), t.dec k i ct, encode y) (a, v.read 0 64)
    have old' (c) (m : c ∈ t.edges.map (·.1.1)) {b} (r : Known νR (keyOf t c) b T') : Known νR (pk t.shownPairs
      (t.edges ++ [((a, encode x), t.dec k i ct, encode y)]) (t.halves ++ [(a, v.read 0 64)]) c) b T' := (old c m).symm ▸ r
    have hv : (t.halves ++ [(a, v.read 0 64)]).lookup a = some (v.read 0 64) := by
      have : t.halves.lookup a = none := List.lookup_eq_none_iff.2 fun p mp => by
        simpa using fun q : a = p.1 => c (h.halves ▸ List.mem_map.2 ⟨p, mp, q.symm⟩)
      simp [List.lookup_append, this]
    have new : Known νR (pk t.shownPairs (t.edges ++ [((a, encode x), t.dec k i ct, encode y)]) (t.halves ++ [(a, v.read 0 64)]) a) (xor64 v' v) T' := by
      have e1 : t.edges.find? (·.1.1 = a) = none := List.find?_eq_none.2 fun z m e => c (List.mem_map.2 ⟨z, m, by simpa using e⟩)
      have ns : t.shownPairs.lookup a = none := List.lookup_eq_none_iff.2 fun p mp => by
        simpa using fun q : a = p.1 => na ((h.keysShown a).1 (List.mem_map.2 ⟨p, mp, q.symm⟩)).2
      unfold pk; simp only [ns, hv, List.find?_append, e1, List.find?_cons, decide_true, Option.none_or, Option.elim, Option.getD_some]
      rw [← xor64_eq]; exact kn.map _
    have sub : t.edges.map (·.1.1) ⊆ (t.edges ++ [((a, encode x), t.dec k i ct, encode y)]).map (·.1.1) := by simp
    have kp : ∀ e < t.names.length, ∀ b, Known νR (nameAt t e) b T' → Known νR (nm (pk t.shownPairs (t.edges ++ [((a, encode x), t.dec k i ct, encode y)])
        (t.halves ++ [(a, v.read 0 64)])) t.made e) b T' := fun e _ b => nm_move (fun z m =>
      (u.know.keyed _ (h.made z m).1).imp fun _ r => ⟨r, (old _ (h.made z m).1).symm ▸ r⟩) rfl
    refine w _ _ _ _ (.inl ⟨u.know.pairs.length_eq, ?_, u.same, u.nameNone, fun c m => ?_, fun e m a' ea n' => ?_,
      snoc (u.know.pairs.imp fun _ _ r => r.move sub fun c m _ r => old' c m r) ⟨by simp, new⟩,
      u.know.names.imp fun _ _ r => r.move le_rfl kp, u.know.sources.imp fun _ _ r => r.move (List.prefix_refl _) le_rfl kp⟩)
    · rw [pair_tried]
      have o : ∃ y ∈ ρ.made[a]?, some i = some y.sender ∨ some i = some y.host := by
        rw [h.caps, List.getElem?_map] at c'
        cases q : ρ.made[a]? with
        | none => simp [q] at c'
        | some z => exact ⟨z, rfl, .inl (by simpa [q, eq_comm] using c')⟩
      exact { ht with
        pairsOf := po, len := pl _, owned := owned_snoc h fun c' q => Sum.inl.inj q ▸ o
        edges := by rw [List.map_append]; exact h.edges.concat c |>.perm (by simp)
        halves := by simp [h.halves]
        keysShown := fun c' => (h.keysShown c').trans (and_congr_left fun s' => by
          have : c' ≠ a := fun q => na (q ▸ s'); simp only [List.map_append, List.mem_append]; simp [this])
        made := fun z m => ⟨sub (h.made z m).1, (h.made z m).2⟩ }
    · rw [List.map_append] at m
      rcases List.mem_append.1 m with m | m
      · exact (u.know.keyed c m).imp fun _ r => old' c m r
      · obtain rfl : c = a := by simpa using m
        exact ⟨_, new⟩
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨v₀, k₀, q⟩ := u.know.half e m a' ea n'
        exact ⟨v₀, k₀, by show (t.halves ++ _).lookup _ = _; rw [List.lookup_append, q]; rfl⟩
      · obtain rfl := List.mem_singleton.1 m
        have : kemPt ρ (.inl a') (encode y) = (.inr a', encode y) := if_pos ⟨rfl, h.shownK ▸ n'⟩
        rw [show t.dec k i ct = .inl a' from ea, this] at kn'
        exact ⟨v, kn', hv⟩
theorem step_run (n y) {F F'} (xt : Extra νR F') (w : ∀ b T b' T', Post k t g (.run n y) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k (.run n y) (s, ρ)) T) F ≤ avg (lazyT νR (level k 2 t (.run n y)) T') F' := by
  have ne : label "run" ≠ label "pair" := label_ne (by decide) (by decide) (by decide)
  have p := pairT (s := s) (ρ := ρ) (t := t) n ne (encode y)
  have r := getD_rel (a := []) (c := .inr []) u.know.pairs rfl n
  have no : t.namesOf ++ [t.pairsOf.getD n none] = s.namesOf ++ [s.pairsOf.getD n none] := by rw [h.namesOf, h.pairsOf]
  rw [left_run]
  by_cases e : ∃ c, t.pairs.getD n (.inr []) = .inl c ∧ c ∉ t.shownPairs.map (·.1)
  swap
  · rw [right_run_raw k e]
    refine (p.maps fun v T T' u => .inl ⟨u.know.names.length_eq, { h with namesOf := no, made := fun z m => ⟨(h.made z m).1, ?_, (h.made z m).2.2⟩ },
      u.same, fun c l => u.nameNone c (by simp at l; omega), { u.know with
        names := snoc (u.know.names.imp fun _ _ r => r.move (by simp) fun _ _ _ r => r) rfl
        sources := u.know.sources.imp fun _ _ r => r.move (List.prefix_refl _) (by simp) fun _ _ _ r => r }⟩) T T' F F' u w
    have := (h.made z m).2.1; simp; omega
  obtain ⟨c, e, hid⟩ := e
  rw [right_run k e hid, avg_lazy_map]; rw [e] at p r; rw [pairAt_inl] at p
  refine touch (p.known (noDraw_bind (noDraw_pk ..) fun _ _ => trivial)) u xt _ ?_
  rintro v T _ T' ⟨rfl, u, kn⟩
  have cc := classOf_cases (t := t) c y
  have lt : classOf t c y < t.names.length + 1 := cc.elim (fun m => (h.made _ m).2.1.trans (Nat.lt_succ_self _)) fun m => by omega
  have kp : ∀ e < t.names.length, ∀ b, Known νR (nameAt t e) b T' → Known νR (nameAt (ran t n c y) e) b T' := fun e l b r => by
    show Known νR (nm (keyOf t) (ran t n c y).made e) b T'
    unfold nm; rw [find_ran y l]; exact r
  refine w _ _ _ _ (.inl ⟨u.know.names.length_eq, { h with namesOf := no, made := fun z m => ?_ }, u.same,
    fun c l => u.nameNone c (by simp [ran] at l; omega), { u.know with
      names := snoc (u.know.names.imp fun _ _ r => r.move (by simp [ran]) kp) ⟨by simpa [ran] using lt, ?_⟩
      sources := u.know.sources.imp fun _ _ r => r.move (List.prefix_refl _) (by simp [ran]) kp }⟩)
  · have one (z) (m : z ∈ t.made) (e : z.2 = classOf t c y) : z.1 = (c, encode y) :=
      cc.elim (fun m' => (h.made z m).2.2 _ m' e) fun m' => by have := (h.made z m).2.1; omega
    simp only [ran, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at m ⊢
    rcases m with m | rfl
    · refine ⟨(h.made z m).1, (h.made z m).2.1.trans (Nat.lt_succ_self _), ?_⟩
      rintro z' (m' | rfl); exacts [(h.made z m).2.2 z' m', one z m]
    · refine ⟨r.1, lt, ?_⟩
      rintro z' (m' | rfl); exacts [fun e => (one z' m' e.symm).symm, fun _ => rfl]
  · show Known νR (nm (keyOf t) (ran t n c y).made _) _ _
    rw [nm_new _ y fun z m => (h.made z m).2]; exact kn.map _
end MoulinHelped.Adaptive.OnBytes.Linking.Name
