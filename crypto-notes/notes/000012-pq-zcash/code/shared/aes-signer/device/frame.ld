ENTRY(_start)
SECTIONS {
 . = 0x08000000;
 .text : { *.0.o(.text* .rodata*) *.1.o(.text* .rodata*) . = ALIGN(64); _se = .; *(.text*) *(.rodata*) . = ALIGN(64); etx = .; KEEP(*(.dig)) }
 .xb 0x2003C000-SIZEOF(.xb) (NOLOAD) : { _x0 = .; *(.xb) . = ALIGN(64); _x1 = .; }
 .keep 0x2003C200 (NOLOAD) : { KEEP(*(.keep)) KEEP(*(.keep2)) . = 0x2003C380; _kend = .; }
 .bss (NOLOAD) : { *(.data*) *(.bss*) *(COMMON) . = ALIGN(8); _bend = .; }
 _slo = 0x2003F908;
 ASSERT(_bend <= _slo, "RAM")
 /DISCARD/ : { *(.ARM.exidx*) }
}
