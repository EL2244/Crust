import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayKemOps
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayKemRead
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayOps
/-! # Encapsulations and pair keys -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable (k : Kit G)

theorem up {i : ℕ} (q : store β j (p + i) s w) (e : i ≤ 4 := by decide) : store β j (p + 4) s w := q.mono le_rfl (by omega) q.1.cap
theorem may_made : Made 200 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] j p (s : HiddenStore G) a a' w u u', store β j p s w →
    seat a u → seat a' u' → Ev E (pair (pair w u) u') (s.May k a a') (sized 2) g (2 ^ 13 + 3 * π) := by
  apply Exists.intro; refine ⟨fun E β π L j p s a a' w u u' h h' h'' => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩; have : Has _ a u := ⟨h'⟩; have : Has _ a' u' := ⟨h''⟩
    have K := Ev.wantCode (E := E) (v := pair (pair w u) u') (e := (a, a'))
    have A := K.comp fun _ e => e.1 ▸ L.paired a a'
    have B : Ev E (pair (pair w u) u') k.r _ (.comp (.box 13) (.num 0)) _ := evAfter L.cap rfl
    have C := ev_used (s := s) K
    unfold HiddenStore.May
    exact Ev.le Ev.want (by simp only [Nat.size_zero]; omega)
  · exact Sized.out.trans (by decide +kernel)
abbrev sent : Rep (Option (Bytes × ℕ)) := maybe (Cost.both (sized (2 ^ 14)) cnt)
theorem ev_sent {y : Bytes} (h : Ev E v y (sized (2 ^ 14)) c m) (h' : Ev E v n hid c' m') :
    Ev E v (some (y, n)) sent (.pair (.num 1) (.pair c c')) (m + m' + 1 + 3) := ev_some (ev_both h (h'.as fun _ => sized_le (by decide)))
theorem held_enc {y : Bytes × Coins} (h : sized (2 ^ 14) y w) : Cost.both (sized (2 ^ 14)) (sized 258) y w :=
  Sub.out (r := Cost.both (sized (2 ^ 14)) (sized (2 ^ 14))) _ _ (Sub.out _ _ h)
theorem enc_made : Made 5000 (Light k (· matches .enc _)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w e hv h h' r => ?_, ?_⟩
  · cases x <;> cases e
    rename_i x
    obtain ⟨s, mem⟩ := z
    have := L.large
    have : Has _ s w := ⟨h'⟩
    apply exLe
    · apply Ex.after (u := pair w v.snd) (c' := .pair (.comp .snd .snd) (.comp .snd .fst)) (k := 7) (e := rfl)
      apply Ex.caseSum (r := sized (2 ^ 14)) (s := sized (2 ^ 14)) (r' := Cost.both sent (store β j (p + 4)))
        (fun x => (direct k (.enc x) ⟨s, mem⟩ : OnCells (Option (Bytes × ℕ) × HiddenStore G))) ((ev_snd hv.2).as (Sub.out _))
      · intro o
        have : Has seat o.a o.w := ⟨o.ok.1 ▸ seat_sized (E := E) o.a⟩
        simp only [direct, HiddenStore.answer, via_option, via_map, via_sample, via_pure]
        apply exOpt (r := seat) inferInstance (exPure (ev_both evNone (evAs s fun _ q => up (i := 0) q)))
        intro g
        apply exMap inferInstance
        intro t
        apply Ev.keep ((ev_enc (y := (k.K.gen (s.seeds o.a)).1) (x := t.a) (ev_key Ev.wantCode (L.short _).1) inferInstance le_rfl).as
          (r' := Cost.both (sized (2 ^ 14)) (sized 258)) fun _ => held_enc)
        generalize k.K.enc (k.K.gen (s.seeds o.a)).1 t.a = y
        intro a ha
        have : Has _ y a := ⟨ha⟩
        apply Ev.keep (x := if s.May k g.a o.a then (some (y.1, s.kems.length), { sealed s (g.a, List.ofFn y.2) (o.a, y.1) with
          kems := s.kems ++ [.inl s.cts.length] }) else (none, s)) (r := Cost.both sent fun t y => store β j (p + 2) t y ∧ t.sources.length < j)
        · apply evIte ((((inferInstance : Ev E _ s _ _ _).two (inferInstance : Ev E _ g.a _ _ _)).two Ev.want).comp
            fun _ ⟨_, _, q, ⟨_, _, q', a, a'⟩, a''⟩ => q ▸ q' ▸ (may_made k).spec E β π j p s g.a o.a _ _ _ a a' a'')
          · exact fun _ => ev_both (ev_sent inferInstance inferInstance) ((ev_kem (s := sealed s (g.a, List.ofFn y.2) (o.a, y.1)) (ev_sealed inferInstance
              (ev_both (ev_both inferInstance evCode) (ev_both Ev.want inferInstance)) r.1) (ev_hid (x := s.cts.length) inferInstance) r.2.1
              fun _ e => by cases e; simp [sealed]).as fun _ q => ⟨q, r.2.2.2.2.1⟩)
          · exact fun _ => ev_both evNone (evAs s fun _ q => ⟨q.mono le_rfl (by omega) q.1.cap, r.2.2.2.2.1⟩)
        · intro a' ha'
          exact ev_both (c := .comp .fst .snd) (m := 3) ⟨_, _, rfl, ha'.1, le_rfl⟩ (ev_note 32 (c := .comp .snd .snd) (m := 3) ⟨_, _, rfl, ha'.2.1, le_rfl⟩
            (ev_open evCode) ha'.2.2 L.large.1 List.length_ofFn)
      · intro o
        simp only [direct, HiddenStore.answer, via_map, via_sample]
        apply exMap inferInstance
        intro t
        apply Ev.keep ((ev_enc (y := o.a) (x := t.a) inferInstance inferInstance (by decide)).as
          (r' := Cost.both (sized (2 ^ 14)) (sized 258)) fun _ => held_enc)
        generalize k.K.enc o.a t.a = y
        intro a ha
        have : Has _ y a := ⟨ha⟩
        exact ev_both (ev_sent inferInstance inferInstance) ((ev_note 32 (ev_kem inferInstance (ev_open evCode) r.2.1 fun _ e => nomatch e)
          (ev_open evCode) r.2.2.2.2.1 L.large.1 List.length_ofFn).as fun _ q => up q)
    · unfold big; norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)

theorem ev_mix {x y : Stream} (h : Ev E v x front c m) (h' : Ev E v y front c' m') :
    Ev E v (xor64 x y) (sized 520) (.comp mix_made.code (.pair c c')) (m + m' + 1 + 2 ^ 22 + 1) :=
  ((h.two h').comp fun _ ⟨_, _, e, q, q'⟩ => e ▸ mix_made.spec E x y _ _ q q').as fun _ => sized_le (by decide)
theorem hidden_eq (n : ℕ) : s.hiddenKem n = (s.kems.getD n (.inr [])).elim (fun c => if c ∈ s.shownKems then none else some c) fun _ => none := by
  unfold HiddenStore.hiddenKem; cases s.kems.getD n (.inr []) <;> simp [Option.filter]
theorem hidden_lt (g : Good β j s) {a : ℕ} (e : s.hiddenKem n = some a) : a < s.cts.length := by
  rw [hidden_eq, List.getD_eq_getElem?_getD] at e
  rcases q : s.kems[n]? with _ | c | c <;> simp only [q, Option.getD_none, Option.getD_some, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at e
  split_ifs at e; cases e
  exact g.kems _ (List.mem_of_getElem? q)
theorem pair_eq {z : Seen G} (h : Stored.Filled z.s z.m) (o ct n x y) : direct k (.pair o ct n x y) z = (z.s.pairs.length, ·) <$>
    (z.s.hiddenKem n).elim (z.kem (z.s.kems.getD n (.inr [])) (encode x) >>= fun u => (fun u' => paired z.s o (.inr (xor64 u u'))) <$>
      z.kem (z.s.dec k o ct) (encode y)) fun a =>
    if (z.s.dec k o ct).elim (fun c => ¬ c ∈ z.s.shownKems ∧ ((c, encode y), .inl a, encode x) ∈ z.s.edges) fun _ => False then
      pure (paired z.s o (z.s.dec k o ct))
    else (fun u => joined (paired z.s o (.inl a)) (a, encode x) (z.s.dec k o ct, encode y) (u.read 0 64)) <$> z.kem (z.s.dec k o ct) (encode y) := by
  have K (e y) : (HiddenStore.kemAt { z.s with pairsOf := z.s.pairsOf ++ [some o] } e y).via (read z.m) = z.kem e (encode y) := via_kem h e y
  have H : HiddenStore.hiddenKem { z.s with pairsOf := z.s.pairsOf ++ [some o] } n = z.s.hiddenKem n := rfl
  simp only [direct, HiddenStore.answer, via_map, H]
  congr 1
  cases z.s.hiddenKem n
  · simp only [via_bind, K, via_pure]; rfl
  · simp only [via_ite, via_map, K, via_pure]
    exact if_congr (by cases z.s.dec k o ct <;> simp) rfl rfl
theorem pair_made : Made 40000 (Light k (· matches .pair ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w e hv h h' r => ?_, ?_⟩
  · cases x <;> cases e
    rename_i o ct n x y
    obtain ⟨u₂, u₃, u₄, u₅, rfl, h₂, h₃, h₄, h₅⟩ := hv
    have g : Big (big β) := by have := L.large; unfold Big big; omega
    have := g.1
    rw [pair_eq k h.filled]
    apply exLe
    · apply Ex.after (u := pair (pair (pair (pair (pair (pair u w) (code o)) u₂) u₃) u₄) u₅) (c' := .pair (.pair (.pair (.pair (.pair .snd
        (.comp (placeCode 1) .fst)) (.comp (placeCode 2) .fst)) (.comp (placeCode 3) .fst)) (.comp (placeCode 4) .fst)) (.comp (placeCode 5) .fst))
        (k := 51) (e := rfl)
      have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ o (code o) := ⟨seat_sized (E := E) o⟩
      have : Has _ ct u₂ := ⟨h₂⟩; have : Has _ n u₃ := ⟨h₃⟩
      have : Has (strings (big β) 8) x u₄ := ⟨h₄⟩; have : Has (strings (big β) 8) y u₅ := ⟨h₅⟩
      apply exKeep (ev_parts (l := x) inferInstance g)
      generalize encode x = x
      intro a ha
      have : Has _ x a := ⟨ha⟩
      apply exKeep (ev_parts (l := y) inferInstance g)
      generalize encode y = y
      intro a' ha'
      have : Has _ y a' := ⟨ha'⟩
      apply exKeep ((ev_decaps k (s := z.s) (h := o) (ct := ct) inferInstance inferInstance inferInstance).mono
        (r' := fun e u => secret e u ∧ ∀ c, e = .inl c → c < z.s.cts.length) (fun _ q => ⟨q, fun _ => dec_lt k⟩) le_rfl)
      generalize z.s.dec k o ct = e
      rintro t ⟨ht, l⟩
      have : Has _ e t := ⟨ht⟩
      apply exMap (r := store β j (p + 4))
      · apply exOpt (r := fun a u => hid a u ∧ a < z.s.cts.length)
        · exact (Ev.caseSum (r' := maybe hid) (o := z.s.kems.getD n (.inr [])) (Sum.elim (fun c => if c ∈ z.s.shownKems then none else some c) fun _ => none)
            inferInstance (fun c => evIte inferInstance (fun _ => evNone) fun _ => ev_some (ev_snd c.ok)) fun _ => evNone).as fun _ q => by
            rw [← hidden_eq] at q
            cases e : z.s.hiddenKem n <;> rw [e] at q; exacts [q, ⟨q.1, q.2, hidden_lt h'.1 e⟩]
        · apply exBind (r := front) (ex_kem (i := false) inferInstance inferInstance inferInstance inferInstance (by omega))
          intro s₁
          apply exMap (r := front) (ex_kem (i := false) inferInstance inferInstance inferInstance inferInstance (by omega))
          intro s₂
          exact (ev_paired inferInstance inferInstance (ev_open (ev_mix inferInstance (ev_snd s₂.ok))) r.2.2.1 nofun).as fun _ q => up q
        · intro c
          have : Has hid c.a c.w := ⟨c.ok.1⟩
          apply exIte inferInstance
          · exact fun _ => exPure ((ev_paired inferInstance inferInstance inferInstance r.2.2.1 l).as fun _ q => up q)
          · intro _
            apply exMap (r := front) (ex_kem (i := false) inferInstance inferInstance inferInstance inferInstance (by omega))
            exact fun s₁ => (ev_joined (ev_paired inferInstance inferInstance (ev_hid Ev.want) r.2.2.1 fun _ e => by cases e; exact c.ok.2)
              (ev_both Ev.want inferInstance) (evCode (by omega)) ((ev_block 0 (ev_snd s₁.ok)).as fun _ q => ⟨q, by simp [Stream.read]⟩)
              r.2.2.2.2.2.1 c.ok.2).as fun _ q => up (i := 3) q
      · exact fun s₁ => ev_both evCode (ev_snd s₁.ok)
    · simp only [lay, Bool.false_eq_true, if_false]; norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
