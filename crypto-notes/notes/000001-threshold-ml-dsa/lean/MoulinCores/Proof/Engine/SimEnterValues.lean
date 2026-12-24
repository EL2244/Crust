import MoulinCores.Proof.Engine.SimEnterPlan
import MoulinCores.Proof.Engine.Basic

/-! # Shares, residues and dithers agree at an entry -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Enter
namespace EnterValue
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

theorem share_alg {H σ : Type} (w : Words H σ 16) (z : w.R) (B : Finset H) (L : w.R) (k : ℕ) (x : ℤ) (y : H → w.R) (j : H) :
    w.pr (L * k * w.pts.fill z B (w.alg x) y j) =
      w.pr (L * w.pts.phi z B (w.pts.x j)) * k * x + w.pr (L * k * w.pts.fill z B 0 y j) := by
  have e : L * k * w.pts.fill z B (w.alg x) y j =
      w.alg (k * x) * (L * w.pts.phi z B (w.pts.x j)) + L * k * w.pts.fill z B 0 y j := by
    simp only [SeedEngine.Points.fill, map_mul, map_natCast]; ring
  rw [e, map_add, w.linear]; ring

theorem number_lt (b : Fin 4 → Bit) : number b < 16 := by
  have h (i) := ZMod.val_lt (b i)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Circuits.number, Fin.sum_univ_four]
  norm_num
  omega

theorem hidden_lt (o : F.Order) (i : Place) (g : Fin F.core.holders → Fin 4 → Bit) : ∑ h with o.Hidden (C' := C') i h, number (g h) < 16 := by
  have one : #{h | o.Hidden (C' := C') i h} ≤ 1 := card_le_one.2 fun a ha b hb => by
    have ha := (mem_filter.1 ha).2; have hb := (mem_filter.1 hb).2
    rcases lt_trichotomy a b with l | l | l
    · exact absurd (hb.2 a l) ha.1
    · exact l
    · exact absurd (ha.2 b l) hb.1
  rcases eq_empty_or_nonempty {h | o.Hidden (C' := C') i h} with e | ⟨a, ha⟩
  · rw [e]; simp
  · rw [eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => card_le_one.1 one b hb a ha⟩, sum_singleton]; exact number_lt _

theorem dithers (ok : F.Ok) (sub : C ⊆ C'.1) (o : F.Order) (a : F.Index) (t : F.Streams) (i : Place) :
    ∑ l ∈ p.signers o.crew \ C, ((∑ h with F.holder o.crew i h = l, number ((tot o t).dither a h i) : ℕ) : Fq) =
      (hiddenDither C' o t a).modq i + (o.others (C' := C') t (· ∉ C) a i : Fq) := by
  have e₁ : (hiddenDither C' o t a).modq i = ((∑ h with o.Hidden (C' := C') i h, number ((tot o t).dither a h i) : ℕ) : Fq) := by
    show (((((∑ h with o.Hidden (C' := C') i h, number ((tot o t).dither a h i) : ℕ) : ZMod 16)).val : ℕ) : Fq) = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hidden_lt o i _)]
  have e₂ : o.others (C' := C') t (· ∉ C) a i =
      ∑ h with ¬ o.Hidden (C' := C') i h ∧ F.holder o.crew i h ∉ C, number ((tot o t).dither a h i) := by
    unfold Order.others; congr
  rw [e₁, e₂, ← Nat.cast_sum, ← Nat.cast_add]
  congr 1
  simp only [sum_filter]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_ite_eq]
  have m := (ok.roles o.crew).2.2.2 i h
  by_cases c : F.holder o.crew i h ∈ C
  · have : ¬ o.Hidden (C' := C') i h := fun x => x.1 (sub c)
    simp [c, this]
  · by_cases d : o.Hidden (C' := C') i h <;> simp [c, d, m]
end EnterValue
open EnterValue

theorem enterValues (out : ValuesOut) : EnterValues := by
  intro p F C C' X N key l r' n o rid B r a G R hA hr has
  obtain ⟨e₁, e₂, e₃, res⟩ := R.names.request n o r hA.1 hr
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun t i => dithers G.frame G.setting.within o a t i⟩
  · obtain ⟨pa, q, hq, ⟨i, hi, nw⟩, same⟩ := R.names.carried j n r (.nonce (r.nonce a)) hr hj
      ⟨e₁.trans has.1, a, e₃ ▸ has.2, .inl rfl⟩
    simp only [planOf]
    generalize r.nonce a = ν' at *
    obtain ⟨n', i'⟩ := ν'
    change l.1.1.desk.book.status j n' = _ at pa
    change l.1.1.desk.book.requests[n']? = _ at hq
    have prog : q.program = .nonces ∧ i' = i := by
      revert nw; cases q.program <;> simp [Item.batch]
    obtain ⟨prog, rfl⟩ := prog
    obtain ⟨o', ho'⟩ : ∃ o', l.1.1.orders[n']? = some o' := by
      have := (List.getElem?_eq_some_iff.1 hq).1
      exact ⟨_, List.getElem?_eq_getElem (R.names.orders.2 ▸ this)⟩
    obtain ⟨rid', B', A'⟩ := R.names.named n' o' ho'
    obtain ⟨f₁, f₂, f₃, -⟩ := R.names.request n' o' q ho' hq
    obtain ⟨o'', x'', le, req, -, -, fair, -⟩ := R.sound.request rid' B' A'.2.2.1
    obtain rfl : o' = o'' := Sum.inl.inj (A'.2.2.2.symm.trans x'')
    have lt : i' < F.most := by omega
    have has' : o'.Has .nonces ⟨i', lt⟩ := ⟨f₁ ▸ prog, f₃ ▸ hi⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((R.names.results j n').1.2 pa)
    obtain ⟨-, m, hm, st⟩ := (R.names.results j n').2 w hw
    obtain ⟨-, -, o₂, rid₂, B₂, A₂, -, ro⟩ := R.names.runs.1 j m n' hm
    obtain ⟨rfl, rfl, rfl⟩ := A'.unique A₂
    obtain ⟨y, fy⟩ : ∃ y, B'.first = some (w.digest, y) := by
      rcases ro with ro | ro | ⟨_, ro⟩ | ⟨w', B₃, y, ro, h₃, fy⟩ <;> rw [st] at ro <;> cases ro
      obtain rfl : B₃ = B' := Option.some.inj (h₃.symm.trans A'.2.2.1)
      exact ⟨y, fy⟩
    obtain ⟨done, -, uniq⟩ := R.sound.first rid' B' o' _ y A'.2.2.1 A'.2.2.2 fy
    obtain ⟨rid₃, B₃, y₃, got, h₃, fy₃, -, res₃⟩ := R.sound.passed j m w st
    obtain rfl := uniq rid₃ B₃ y₃ h₃ fy₃
    obtain rfl : B₃ = B' := Option.some.inj (h₃.symm.trans A'.2.2.1)
    obtain rfl : y₃ = y := (Prod.mk.inj (Option.some.inj (fy₃.symm.trans fy))).2
    have sp := ((R.desks.passed n').2 o' rid₃ B₃ _ y₃ j A' fy pa).2.2
    have nx := R.secrets.nonces n' o' rid₃ B₃ ⟨i', lt⟩ A' done.born has'
    have S : p.signers o.crew = p.signers o'.crew := by rw [← e₂, ← same, f₂]
    have pr : B₃.req.prog = o'.program' (X.layout o') := by rw [req]; rfl
    funext k
    have val := ((out p F C C' X o' key.2.1 (B₃.hand (l.1.2.streams B₃.req.prog rid₃)) (B₃.privs 0) B₃.named B₃.stage G le (pr ▸ fair _)
      done.stage ⟨i', lt⟩).1 has').1 k
    have outk : o'.out (C := C) (C' := C') (.short ⟨16, by omega⟩) (⟨i', lt⟩, k) = some ⟨Order.nonceWire ⟨i', lt⟩ k _, none, ∅⟩ :=
      if_pos ⟨has', rfl⟩
    simp only [outk, Option.map_some, Option.some.injEq] at val
    have pt : l.1.1.point j (n', i') (.short ⟨16, by omega⟩) (·, k) =
        F.short.pts.fill (F.short.slot (F.nonceSlot i')) C'.1 (F.short.alg (nonceX o' (l.1.2.streams B₃.req.prog rid₃) ⟨i', lt⟩ k)) (y₃ (.short ⟨16, by omega⟩) (⟨i', lt⟩, k)) j := by
      unfold Home.point
      rw [dif_pos lt, hw, res₃ 0, Option.bind_some, (R.sound.result_fit valuesLoose G h₃ ..).2 (.short ⟨16, by omega⟩) _ nofun nofun]
      show (((B₃.req.prog.out (.short ⟨16, by omega⟩) (⟨i', lt⟩, k)).map _).map _).getD 0 = _
      generalize l.1.2.streams B₃.req.prog rid₃ = t at val ⊢
      unfold Record.run
      rw [pr]
      change (((o'.out (C := C) (C' := C') (.short ⟨16, by omega⟩) (⟨i', lt⟩, k)).map _).map _).getD 0 = _
      rw [outk]
      exact congrArg (fun v => F.short.pts.fill (F.short.slot (F.nonceSlot i')) C'.1 v (y₃ (.short ⟨16, by omega⟩) (⟨i', lt⟩, k)) j) val
    unfold Home.share
    rw [pt, sp, share_alg, S]
    change _ = Split.share (o'.split y₃ i') (r'.1.2.2.1.nonces (n', (⟨i', lt⟩ : F.Index))).x j k
    rw [nx]
    simp only [Split.share, Order.split, dif_pos lt]
    rfl
  · obtain ⟨z, hz⟩ : ∃ z, o.carried a (p.slot i) = some z := Option.ne_none_iff_exists'.1 fun e => hi ⟨has, e⟩
    obtain ⟨n', o', rid', B', y', ω, A', fy, nw, is, car⟩ := R.secrets.carried rid B o a _ z hA.2.2.1 hA.2.2.2 has hz ⟨i, rfl⟩
    obtain ⟨n'', bt, cr⟩ := ((res a has).2 (p.slot i)).2 z hz
    obtain ⟨o₂, rid₂, B₂, y₂, A₂, fy₂, -⟩ := R.names.batch _ _ bt
    obtain rfl := (R.sound.first rid' B' o' _ y' A'.2.2.1 A'.2.2.2 fy).2.2 rid₂ B₂ y₂ A₂.2.2.1 fy₂
    obtain rfl : n' = n'' := At.number R.names A' A₂
    obtain ⟨ω₀, u, v⟩ := R.secrets.cores n' o' _ B' z.2.2 _ A' (R.sound.first _ B' o' _ y' A'.2.2.1 A'.2.2.2 fy).1.born nw
    have hg := (G.frame.engine.2.2 i).symm
    rw [(car i rfl).1, ← residues_first G.frame (v _ hg) (is _ hg), ← u.1, MoulinCores.Request.blockAt, cr]; rfl

end MoulinCores.Run
