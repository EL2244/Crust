import BlakeMatrices.CheckRowsOutputs
import BlakeMatrices.CheckRowsFour
import BlakeMatrices.CheckRowsEight
import BlakeMatrices.CheckRowsTwelve
import BlakeMatrices.CheckRowsSixteen
import BlakeMatrices.CheckRowsTwenty
open GeneratorSemantics
theorem GeneratorSemantics.chk_app (a n k : Nat) (h1 : chkMain a n = true) (h2 : chkMain (a+n) k = true) : chkMain a (n+k) = true := by
  unfold chkMain at *; rw [← List.range'_append_1, List.all_append, h1, h2]; rfl
theorem GeneratorSemantics.ca328 : chkMain 328 8 = true := chk_app 328 4 4 cm328 cm332
theorem GeneratorSemantics.ca324 : chkMain 324 12 = true := chk_app 324 4 8 cm324 ca328
theorem GeneratorSemantics.ca320 : chkMain 320 16 = true := chk_app 320 4 12 cm320 ca324
theorem GeneratorSemantics.ca316 : chkMain 316 20 = true := chk_app 316 4 16 cm316 ca320
theorem GeneratorSemantics.ca312 : chkMain 312 24 = true := chk_app 312 4 20 cm312 ca316
theorem GeneratorSemantics.ca308 : chkMain 308 28 = true := chk_app 308 4 24 cm308 ca312
theorem GeneratorSemantics.ca304 : chkMain 304 32 = true := chk_app 304 4 28 cm304 ca308
theorem GeneratorSemantics.ca300 : chkMain 300 36 = true := chk_app 300 4 32 cm300 ca304
theorem GeneratorSemantics.ca296 : chkMain 296 40 = true := chk_app 296 4 36 cm296 ca300
theorem GeneratorSemantics.ca292 : chkMain 292 44 = true := chk_app 292 4 40 cm292 ca296
theorem GeneratorSemantics.ca288 : chkMain 288 48 = true := chk_app 288 4 44 cm288 ca292
theorem GeneratorSemantics.ca284 : chkMain 284 52 = true := chk_app 284 4 48 cm284 ca288
theorem GeneratorSemantics.ca280 : chkMain 280 56 = true := chk_app 280 4 52 cm280 ca284
theorem GeneratorSemantics.ca276 : chkMain 276 60 = true := chk_app 276 4 56 cm276 ca280
theorem GeneratorSemantics.ca272 : chkMain 272 64 = true := chk_app 272 4 60 cm272 ca276
theorem GeneratorSemantics.ca268 : chkMain 268 68 = true := chk_app 268 4 64 cm268 ca272
theorem GeneratorSemantics.ca264 : chkMain 264 72 = true := chk_app 264 4 68 cm264 ca268
theorem GeneratorSemantics.ca260 : chkMain 260 76 = true := chk_app 260 4 72 cm260 ca264
theorem GeneratorSemantics.ca256 : chkMain 256 80 = true := chk_app 256 4 76 cm256 ca260
theorem GeneratorSemantics.ca252 : chkMain 252 84 = true := chk_app 252 4 80 cm252 ca256
theorem GeneratorSemantics.ca248 : chkMain 248 88 = true := chk_app 248 4 84 cm248 ca252
theorem GeneratorSemantics.ca244 : chkMain 244 92 = true := chk_app 244 4 88 cm244 ca248
theorem GeneratorSemantics.ca240 : chkMain 240 96 = true := chk_app 240 4 92 cm240 ca244
theorem GeneratorSemantics.ca236 : chkMain 236 100 = true := chk_app 236 4 96 cm236 ca240
theorem GeneratorSemantics.ca232 : chkMain 232 104 = true := chk_app 232 4 100 cm232 ca236
theorem GeneratorSemantics.ca228 : chkMain 228 108 = true := chk_app 228 4 104 cm228 ca232
theorem GeneratorSemantics.ca224 : chkMain 224 112 = true := chk_app 224 4 108 cm224 ca228
theorem GeneratorSemantics.ca220 : chkMain 220 116 = true := chk_app 220 4 112 cm220 ca224
theorem GeneratorSemantics.ca216 : chkMain 216 120 = true := chk_app 216 4 116 cm216 ca220
theorem GeneratorSemantics.ca212 : chkMain 212 124 = true := chk_app 212 4 120 cm212 ca216
theorem GeneratorSemantics.ca208 : chkMain 208 128 = true := chk_app 208 4 124 cm208 ca212
theorem GeneratorSemantics.ca204 : chkMain 204 132 = true := chk_app 204 4 128 cm204 ca208
theorem GeneratorSemantics.ca200 : chkMain 200 136 = true := chk_app 200 4 132 cm200 ca204
theorem GeneratorSemantics.ca196 : chkMain 196 140 = true := chk_app 196 4 136 cm196 ca200
theorem GeneratorSemantics.ca192 : chkMain 192 144 = true := chk_app 192 4 140 cm192 ca196
theorem GeneratorSemantics.ca188 : chkMain 188 148 = true := chk_app 188 4 144 cm188 ca192
theorem GeneratorSemantics.ca184 : chkMain 184 152 = true := chk_app 184 4 148 cm184 ca188
theorem GeneratorSemantics.ca180 : chkMain 180 156 = true := chk_app 180 4 152 cm180 ca184
theorem GeneratorSemantics.ca176 : chkMain 176 160 = true := chk_app 176 4 156 cm176 ca180
theorem GeneratorSemantics.ca172 : chkMain 172 164 = true := chk_app 172 4 160 cm172 ca176
theorem GeneratorSemantics.ca168 : chkMain 168 168 = true := chk_app 168 4 164 cm168 ca172
theorem GeneratorSemantics.ca164 : chkMain 164 172 = true := chk_app 164 4 168 cm164 ca168
theorem GeneratorSemantics.ca160 : chkMain 160 176 = true := chk_app 160 4 172 cm160 ca164
theorem GeneratorSemantics.ca156 : chkMain 156 180 = true := chk_app 156 4 176 cm156 ca160
theorem GeneratorSemantics.ca152 : chkMain 152 184 = true := chk_app 152 4 180 cm152 ca156
theorem GeneratorSemantics.ca148 : chkMain 148 188 = true := chk_app 148 4 184 cm148 ca152
theorem GeneratorSemantics.ca144 : chkMain 144 192 = true := chk_app 144 4 188 cm144 ca148
theorem GeneratorSemantics.ca140 : chkMain 140 196 = true := chk_app 140 4 192 cm140 ca144
theorem GeneratorSemantics.ca136 : chkMain 136 200 = true := chk_app 136 4 196 cm136 ca140
theorem GeneratorSemantics.ca132 : chkMain 132 204 = true := chk_app 132 4 200 cm132 ca136
theorem GeneratorSemantics.ca128 : chkMain 128 208 = true := chk_app 128 4 204 cm128 ca132
theorem GeneratorSemantics.ca124 : chkMain 124 212 = true := chk_app 124 4 208 cm124 ca128
theorem GeneratorSemantics.ca120 : chkMain 120 216 = true := chk_app 120 4 212 cm120 ca124
theorem GeneratorSemantics.ca116 : chkMain 116 220 = true := chk_app 116 4 216 cm116 ca120
theorem GeneratorSemantics.ca112 : chkMain 112 224 = true := chk_app 112 4 220 cm112 ca116
theorem GeneratorSemantics.ca108 : chkMain 108 228 = true := chk_app 108 4 224 cm108 ca112
theorem GeneratorSemantics.ca104 : chkMain 104 232 = true := chk_app 104 4 228 cm104 ca108
theorem GeneratorSemantics.ca100 : chkMain 100 236 = true := chk_app 100 4 232 cm100 ca104
theorem GeneratorSemantics.ca96 : chkMain 96 240 = true := chk_app 96 4 236 cm96 ca100
theorem GeneratorSemantics.ca92 : chkMain 92 244 = true := chk_app 92 4 240 cm92 ca96
theorem GeneratorSemantics.ca88 : chkMain 88 248 = true := chk_app 88 4 244 cm88 ca92
theorem GeneratorSemantics.ca84 : chkMain 84 252 = true := chk_app 84 4 248 cm84 ca88
theorem GeneratorSemantics.ca80 : chkMain 80 256 = true := chk_app 80 4 252 cm80 ca84
theorem GeneratorSemantics.ca76 : chkMain 76 260 = true := chk_app 76 4 256 cm76 ca80
theorem GeneratorSemantics.ca72 : chkMain 72 264 = true := chk_app 72 4 260 cm72 ca76
theorem GeneratorSemantics.ca68 : chkMain 68 268 = true := chk_app 68 4 264 cm68 ca72
theorem GeneratorSemantics.ca64 : chkMain 64 272 = true := chk_app 64 4 268 cm64 ca68
theorem GeneratorSemantics.ca60 : chkMain 60 276 = true := chk_app 60 4 272 cm60 ca64
theorem GeneratorSemantics.ca56 : chkMain 56 280 = true := chk_app 56 4 276 cm56 ca60
theorem GeneratorSemantics.ca52 : chkMain 52 284 = true := chk_app 52 4 280 cm52 ca56
theorem GeneratorSemantics.ca48 : chkMain 48 288 = true := chk_app 48 4 284 cm48 ca52
theorem GeneratorSemantics.ca44 : chkMain 44 292 = true := chk_app 44 4 288 cm44 ca48
theorem GeneratorSemantics.ca40 : chkMain 40 296 = true := chk_app 40 4 292 cm40 ca44
theorem GeneratorSemantics.ca36 : chkMain 36 300 = true := chk_app 36 4 296 cm36 ca40
theorem GeneratorSemantics.ca32 : chkMain 32 304 = true := chk_app 32 4 300 cm32 ca36
theorem GeneratorSemantics.ca28 : chkMain 28 308 = true := chk_app 28 4 304 cm28 ca32
theorem GeneratorSemantics.ca24 : chkMain 24 312 = true := chk_app 24 4 308 cm24 ca28
theorem GeneratorSemantics.ca20 : chkMain 20 316 = true := chk_app 20 4 312 cm20 ca24
theorem GeneratorSemantics.ca16 : chkMain 16 320 = true := chk_app 16 4 316 cm16 ca20
theorem GeneratorSemantics.ca12 : chkMain 12 324 = true := chk_app 12 4 320 cm12 ca16
theorem GeneratorSemantics.ca8 : chkMain 8 328 = true := chk_app 8 4 324 cm8 ca12
theorem GeneratorSemantics.ca4 : chkMain 4 332 = true := chk_app 4 4 328 cm4 ca8
theorem GeneratorSemantics.ca0 : chkMain 0 336 = true := chk_app 0 4 332 cm0 ca4
